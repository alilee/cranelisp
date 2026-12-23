//! Row IN2 of `design/typecheck/monomorphisation.md` §3.6.1: an instance is
//! private whatever its template's visibility is.

use std::collections::BTreeSet;

use cranelisp_types::{CallableTarget, Life};

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::tc_with_prims;

/// One template of each kind, each used at `Int` by `main`.
const PROGRAM: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftrait Tag (tag [self] primitives/Int) (both [self] (from-default self)))\n\
     (defn from-default [x] x)\n\
     (impl Tag primitives/Int (defn tag [x] x))\n\
     (impl Tag (Box a) (defn tag [b] 7))\n\
     (defn open [x] x)\n\
     (defn- shut [x] x)\n\
     (defn arms ([x] x) ([x y] x))\n\
     (defn main [] (match (both (Bx (open (shut (arms (tag (Bx 1))))))) [(Bx v) v]))\n";

/// Every instance as its template's name, its template's visibility and its own.
fn instances(tc: &TestFixture) -> BTreeSet<(String, String, String)> {
    let table = tc.symbol_table();
    table
        .all_symbols()
        .filter_map(|(_, binding)| {
            let Life::Concrete {
                minted_from: Some(link),
                ..
            } = &binding.callable()?.arm.life
            else {
                return None;
            };
            let template = match &link.template {
                CallableTarget::Binding(name) => name,
                CallableTarget::OverloadArm { owner, .. }
                | CallableTarget::MacroClause { owner, .. } => owner,
                other => panic!("no row for {other:?}"),
            };
            let source = table.get(&template.symbol).expect("the template is here");
            Some((
                template.symbol.to_string(),
                format!("{:?}", source.visibility),
                format!("{:?}", binding.visibility),
            ))
        })
        .collect()
}

// spec: 08-modules §8.3.2 — a glob import carries the public names of a module
// alone, so an instance, which no program names, must not be public
#[test]
fn every_instance_is_private_and_its_template_keeps_its_visibility() {
    let mut tc = tc_with_prims();
    turn(&mut tc, PROGRAM).expect("the program checks");
    let expected = [
        ("Box.Bx", "Public"),
        ("Tag.both$test/Box$test", "Public"),
        ("Tag.tag$test/Box$test", "Public"),
        ("arms", "Public"),
        ("from-default", "Public"),
        ("open", "Public"),
        ("shut", "Private"),
    ]
    .map(|(template, own)| (template.to_string(), own.to_string(), "Private".to_string()));
    assert_eq!(instances(&tc), BTreeSet::from(expected));
}
