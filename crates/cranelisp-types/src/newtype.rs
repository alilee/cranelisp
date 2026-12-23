use serde::{Deserialize, Serialize};

/// Generate a string newtype with standard derives and trait impls.
///
/// Derives: Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize
/// Impls: `Deref<Target=str>`, `From<String>`, `From<&str>`, `AsRef<str>`,
/// `Display`, `Borrow<str>`
#[macro_export]
macro_rules! string_newtype {
    ($name:ident) => {
        #[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
        pub struct $name(String);

        impl std::ops::Deref for $name {
            type Target = str;
            fn deref(&self) -> &str {
                &self.0
            }
        }

        impl From<String> for $name {
            fn from(s: String) -> Self {
                $name(s)
            }
        }

        impl From<&str> for $name {
            fn from(s: &str) -> Self {
                $name(s.to_string())
            }
        }

        impl AsRef<str> for $name {
            fn as_ref(&self) -> &str {
                &self.0
            }
        }

        impl std::borrow::Borrow<str> for $name {
            fn borrow(&self) -> &str {
                &self.0
            }
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(&self.0)
            }
        }

        impl PartialEq<str> for $name {
            fn eq(&self, other: &str) -> bool {
                self.0 == other
            }
        }

        impl PartialEq<&str> for $name {
            fn eq(&self, other: &&str) -> bool {
                self.0 == *other
            }
        }
    };
}

string_newtype!(Symbol);
string_newtype!(ModuleFullPath);
string_newtype!(TraitName);
string_newtype!(TypeName);
string_newtype!(ModuleName);

impl ModuleFullPath {
    /// Whether this path is `ancestor` itself or a dotted descendant of it
    /// (spec §8.7.3: a module's subtree). An empty `ancestor` holds every path.
    pub fn is_in_subtree_of(&self, ancestor: &ModuleFullPath) -> bool {
        let ancestor: &str = ancestor.as_ref();
        ancestor.is_empty()
            || self
                .0
                .strip_prefix(ancestor)
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    }
}
string_newtype!(JitSymbol);
string_newtype!(LinkerSymbol);

/// Fully qualified symbol: module path + local name.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FQSymbol {
    pub module: ModuleFullPath,
    pub symbol: Symbol,
}

impl std::fmt::Display for FQSymbol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.module, self.symbol)
    }
}

/// Fully qualified type name: module path + local type name.
///
/// The resolved-stage identity of a type (Decision 47): every API past
/// typecheck's resolution lift names a type by this value, and bare
/// `TypeName` is syntactic-stage only — `TypeRef` is the as-written form it
/// is lifted from. Equality and hashing cover the whole pair, so a `Point`
/// defined in two modules is two distinct types. Because the module travels
/// with the name, downstream consumers (backend match codegen, display,
/// cache) never reverse-look a module up from a bare name; do not introduce
/// such a map. Binding rule, its two exceptions and rationale:
/// `design/arch/interfaces.md` §"Type System".
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct FQTypeName {
    pub module: ModuleFullPath,
    pub name: TypeName,
}

impl FQTypeName {
    pub fn new(module: ModuleFullPath, name: TypeName) -> Self {
        FQTypeName { module, name }
    }
}

impl std::fmt::Display for FQTypeName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.module, self.name)
    }
}

/// Fully qualified trait name: module path + local trait name.
///
/// The trait-side counterpart of `FQTypeName` under the same resolved-stage
/// rule (Decision 47): past the resolution lift a trait is named only by this
/// value, and bare `TraitName` is syntactic-stage only — `TraitRef` is the
/// as-written form it is lifted from. See `design/arch/interfaces.md`
/// §"Type System".
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct FQTraitName {
    pub module: ModuleFullPath,
    pub name: TraitName,
}

impl FQTraitName {
    pub fn new(module: ModuleFullPath, name: TraitName) -> Self {
        FQTraitName { module, name }
    }
}

impl std::fmt::Display for FQTraitName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.module, self.name)
    }
}

/// Where a symbol's reference is read.
///
/// The reader writes [`Enclosing`](Self::Enclosing) on every symbol. A macro
/// expansion's result carries [`Module`](Self::Module) on the symbols its
/// template wrote, so a name the macro's author wrote binds where the macro
/// is defined (spec §9.8). The frontend writes `Module` on the references that
/// are the compiler's own, in a lowered template and a synthesised macro
/// clause, so no import alias of the program redirects them.
///
/// A scope is read only where a symbol is a reference. A binder, a
/// declaration name, a syntax head, a type variable and quoted data ignore
/// it. [`Sexp`](crate::Sexp) cannot say which positions those are, so every
/// symbol carries one; in the syntax tree only the reference nodes do
/// ([`Expr::Var`](crate::Expr::Var), [`SymbolRef`], [`TypeRef`],
/// [`TraitRef`]).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum ReferenceScope {
    /// The enclosing form's lexical scope, then the module the form is
    /// compiled in. Every symbol the reader produces.
    #[default]
    Enclosing,
    /// That module's top-level scope: its definitions, imports, aliases,
    /// parent and prelude fallback. No local binding binds the reference.
    ///
    /// The name is resolved as written at the module's top level: a bare
    /// name, an alias-led path and `super` are read with it as the referring
    /// module. Access is still judged from the module being compiled
    /// (spec §9.3.4).
    Module(ModuleFullPath),
}

/// Syntactic-stage trait reference — captures **as-written** qualification.
///
/// At the AST stage:
/// - `(impl Display ...)` → `TraitRef { module: None, name: "Display" }`
/// - `(impl fmt/Display ...)` → `TraitRef { module: Some("fmt"), name: "Display" }`
/// - `(impl core.fmt/Display ...)` → `TraitRef { module: Some("core.fmt"), name: "Display" }`
///
/// The `module` field at the syntactic stage may be an import alias OR a full
/// path — whatever the user wrote. Typecheck resolves aliases to the
/// canonical defining-module via the import graph, producing a `FQTraitName`
/// at the resolved-stage boundary per Decision 47.
///
/// `TraitRef` is the **syntactic-stage** counterpart to `FQTraitName` — same
/// structural shape (module + name) but with `Option<ModuleFullPath>` because
/// the syntactic stage captures the user's input directly, including the
/// unqualified case. See `design/arch/bounded-contexts.md` §7
/// "FQTypeName binding" for the producer/consumer split and `spec/02-grammar.md` §2.3.4 /
/// §2.5 + `spec/04-expressions.md` §4.2.2 for the qualified-reference grammar.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TraitRef {
    pub module: Option<ModuleFullPath>,
    pub name: TraitName,
    /// Where the reference is read; copied from the source symbol it was
    /// built from.
    pub scope: ReferenceScope,
}

impl TraitRef {
    /// A reference as written. `scope` is the scope of the source symbol the
    /// reference is built from; the compiler's own synthesis names
    /// [`ReferenceScope::Enclosing`].
    pub fn new(module: Option<ModuleFullPath>, name: TraitName, scope: ReferenceScope) -> Self {
        TraitRef {
            module,
            name,
            scope,
        }
    }
}

impl std::fmt::Display for TraitRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.module {
            None => write!(f, "{}", self.name),
            Some(m) => write!(f, "{}/{}", m, self.name),
        }
    }
}

/// Syntactic-stage symbol reference — captures **as-written** qualification.
///
/// At the AST stage:
/// - `(Some x)` → `SymbolRef { module: None, name: "Some" }`
/// - `(option/Some x)` → `SymbolRef { module: Some("option"), name: "Some" }`
/// - `(core.option/Some x)` → `SymbolRef { module: Some("core.option"), name: "Some" }`
///
/// `SymbolRef` is the **syntactic-stage** counterpart to `FQSymbol` — same
/// structural shape (module + name) but with `Option<ModuleFullPath>` because
/// the syntactic stage captures the user's input directly, including the
/// unqualified case. Resolves to `FQSymbol` at typecheck via the import graph
/// per Decision 47. The unqualified case (`module: None`) is the common one;
/// resolution looks the name up against current-scope-plus-imports at the
/// `SymbolRef → FQSymbol` lift site inside `check_form` / match-typing.
///
/// Same pattern as `TraitRef` and `TypeRef`. See
/// `design/arch/bounded-contexts.md` §7 "FQTypeName binding" and Decision 47
/// for the producer/consumer split.
///
/// Its consumer is `Pattern::Constructor.name` (a constructor pattern in a
/// `match` arm). The resolved-stage `FQSymbol` is recorded in a sidecar
/// (`MethodResolutions.pattern_ctors`), not on `Pattern`: as for `TraitRef`
/// and `TypeRef`, the syntactic-stage type stays on the AST.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SymbolRef {
    pub module: Option<ModuleFullPath>,
    pub name: Symbol,
    /// Where the reference is read; copied from the source symbol it was
    /// built from.
    pub scope: ReferenceScope,
}

impl SymbolRef {
    /// A reference as written. `scope` is the scope of the source symbol the
    /// reference is built from; the compiler's own synthesis names
    /// [`ReferenceScope::Enclosing`].
    pub fn new(module: Option<ModuleFullPath>, name: Symbol, scope: ReferenceScope) -> Self {
        SymbolRef {
            module,
            name,
            scope,
        }
    }
}

impl std::fmt::Display for SymbolRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.module {
            None => write!(f, "{}", self.name),
            Some(m) => write!(f, "{}/{}", m, self.name),
        }
    }
}

/// Syntactic-stage type reference — captures **as-written** qualification.
///
/// At the AST stage:
/// - `(Option Int)` → `TypeRef { module: None, name: "Option" }`
/// - `(option/Option Int)` → `TypeRef { module: Some("option"), name: "Option" }`
/// - `(core.option/Option Int)` → `TypeRef { module: Some("core.option"), name: "Option" }`
///
/// Same pattern as `TraitRef`; resolves to `FQTypeName` at typecheck via the
/// import graph per Decision 47. The unqualified case (`module: None`) is the
/// common one; resolution looks the name up against current-scope-plus-imports
/// at the `TypeName → FQTypeName` lift site inside `check_form`.
///
/// `TypeRef` is the **syntactic-stage** counterpart to `FQTypeName` — same
/// structural shape (module + name) but with `Option<ModuleFullPath>` because
/// the syntactic stage captures the user's input directly. See
/// `design/arch/bounded-contexts.md` §7 "FQTypeName binding" and `spec/02-grammar.md`
/// §2.3.4 + `spec/04-expressions.md` §4.2.2.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct TypeRef {
    pub module: Option<ModuleFullPath>,
    pub name: TypeName,
    /// Where the reference is read; copied from the source symbol it was
    /// built from.
    pub scope: ReferenceScope,
}

impl TypeRef {
    /// A reference as written. `scope` is the scope of the source symbol the
    /// reference is built from; the compiler's own synthesis names
    /// [`ReferenceScope::Enclosing`].
    pub fn new(module: Option<ModuleFullPath>, name: TypeName, scope: ReferenceScope) -> Self {
        TypeRef {
            module,
            name,
            scope,
        }
    }
}

impl std::fmt::Display for TypeRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.module {
            None => write!(f, "{}", self.name),
            Some(m) => write!(f, "{}/{}", m, self.name),
        }
    }
}

#[cfg(test)]
mod tests;
