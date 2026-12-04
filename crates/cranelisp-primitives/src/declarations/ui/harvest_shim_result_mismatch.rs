// A harvest_only row whose result token (`Owned`) contradicts its body's
// result (`i64`) must not compile.
mod abi_facts {
    #[derive(Clone, Copy)]
    pub(crate) enum AbiKind {
        Scalar,
        OwnedHandle,
    }

    pub(crate) trait AbiHandle: Sized {
        const KIND: AbiKind;
        unsafe fn from_abi(raw: i64) -> Self;
        fn into_abi(self) -> i64;
    }

    impl AbiHandle for i64 {
        const KIND: AbiKind = AbiKind::Scalar;

        unsafe fn from_abi(raw: i64) -> Self {
            raw
        }

        fn into_abi(self) -> i64 {
            self
        }
    }

    impl AbiHandle for super::Owned {
        const KIND: AbiKind = AbiKind::OwnedHandle;

        unsafe fn from_abi(raw: i64) -> Self {
            super::Owned(raw)
        }

        fn into_abi(self) -> i64 {
            self.0
        }
    }
}

struct Owned(i64);

fn body_returns_scalar(value: i64) -> i64 {
    value
}

fn body_returns_owner(value: i64) -> Owned {
    Owned(value)
}

struct Symbol(&'static str);

impl AsRef<str> for Symbol {
    fn as_ref(&self) -> &str {
        self.0
    }
}

struct PrimitiveDef {
    name: Symbol,
    ty: (),
    param_names: Vec<String>,
    docstring: &'static str,
}

struct Scheme {
    type_vars: Vec<()>,
    constraints: (),
    ty: (),
}

enum PrimitiveDecl {
    UserExtern {
        name: &'static str,
        scheme: Box<Scheme>,
        param_names: Vec<String>,
        docstring: &'static str,
        ownership: (),
        shim_name: &'static str,
        shim: *const u8,
        abi_param_kinds: Vec<abi_facts::AbiKind>,
        abi_result_kind: abi_facts::AbiKind,
    },
    HarvestExtern {
        name: &'static str,
        shim_name: &'static str,
        shim: *const u8,
        abi_param_kinds: Vec<abi_facts::AbiKind>,
        abi_result_kind: abi_facts::AbiKind,
    },
}

include!("../../declaration_macro.rs");

primitive_declarations! {
    harvest_only {
        name: "harvest-shim-result-mismatch",
        shim: shim_harvest_result_mismatch(value: i64) -> Owned => body_returns_scalar, call: (value)
    }
}

fn main() {}
