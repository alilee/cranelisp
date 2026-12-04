//! The block a match reaches when every arm's test fails is a trap with no
//! call (`design/backend/backend.md` §7.4; spec §6.5.3, S126-Q5).

use cranelisp_types::{
    Defn, DefnVariant, Expr, FQSymbol, MatchArm, ModuleFullPath, Pattern, Span, Symbol,
    SymbolTable, Type, Visibility,
};

use crate::jit::Jit;
use crate::test_support::clif_blocks;

fn int(value: i64) -> Expr {
    Expr::IntLit {
        value,
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

/// The CLIF of `(defn name [] (match 1 arms…))`, through the production
/// per-body compile.
fn match_clif(name: &str, arms: Vec<MatchArm>) -> String {
    let body = Expr::Match {
        scrutinee: Box::new(int(1)),
        arms,
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
        compiler_generated: false,
    };
    let defn = Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    };
    let tables: dashmap::DashMap<ModuleFullPath, SymbolTable> = dashmap::DashMap::new();
    let user = ModuleFullPath::from("user");
    tables.insert(user.clone(), SymbolTable::new(user.clone()));
    let no_targets: std::collections::HashMap<Span, FQSymbol> = Default::default();
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");
    crate::test_support::probe_defn_clif(&defn, &[], &no_targets, &tables, user, jit.jit_module())
}

/// The labels of the blocks whose whole body is the fallthrough trap.
fn trap_blocks(clif: &str) -> Vec<String> {
    clif_blocks(clif)
        .into_iter()
        .filter(|(_, body)| body.len() == 1 && body[0] == "trap user1")
        .map(|(label, _)| label)
        .collect()
}

// spec: spec/06-pattern-matching.md §6.5.3 — no runtime safety net; the
// fallthrough ends in a trap with no call and no message.
#[test]
fn match_fallthrough_block_is_a_trap_with_no_call() {
    let clif = match_clif(
        "match_trap_probe",
        vec![MatchArm {
            pattern: Pattern::Wildcard {
                span: Span::SYNTHETIC,
            },
            body: int(2),
            span: Span::SYNTHETIC,
        }],
    );
    assert_eq!(trap_blocks(&clif).len(), 1, "one fallthrough trap\n{clif}");
    assert!(
        !clif
            .lines()
            .any(|l| l.contains(" call ") || l.contains("= call ")),
        "the match calls nothing\n{clif}"
    );
    assert!(
        !clif.contains("global_value"),
        "no message is placed\n{clif}"
    );
}

// spec: design/backend/backend.md §7.4 — a match with no arms jumps to the
// trap.
#[test]
fn match_with_no_arms_jumps_to_the_trap() {
    let clif = match_clif("match_no_arms_probe", vec![]);
    let traps = trap_blocks(&clif);
    assert_eq!(traps.len(), 1, "one fallthrough trap\n{clif}");
    let scrutinee_block = clif_blocks(&clif)
        .into_iter()
        .find(|(_, body)| body.iter().any(|l| l.ends_with("iconst.i64 1")))
        .map(|(_, body)| body)
        .expect("the block that evaluates the scrutinee");
    assert_eq!(
        scrutinee_block.last().map(String::as_str),
        Some(format!("jump {}", traps[0]).as_str()),
        "the scrutinee's block jumps to the trap\n{clif}"
    );
}
