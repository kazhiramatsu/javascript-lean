import Test262RegExpHierarchyChain

/-! The constructor alias is obtained by a real prototype read.
Instantiation and all later checks share that same identity. The
TypeError claim also holds before any attempted argument conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpHierarchy
open Objects
open StringFlags (prototype)
open StringScripts (State)
open RegExpKind (Query Observed Observations)

inductive Program where
  | inheritValue (p : Probe)
  | viaConstructor (qs : List Query)
  | isPrototype (f : RegExpKind.Family) (expected : Bool)
  | protoTag (s : Values.Text)
  | instanceTag (s : Values.Text)
  | exec (s : Values.Text)
  deriving Repr, Lean.ToExpr

def tag (name : String) := Tagging.surround (Tagging.ascii name)

def check : Program → Bool
  | .inheritValue p => p.run
  | .viaConstructor qs => qs.all (RegExpKind.query sample)
  | .isPrototype f b => RegExpKind.query origin (.isPrototypeOf f b)
  | .protoTag s => decide (tag "Object" = .primitive (.text s))
  | .instanceTag s => decide (tag "RegExp" = .primitive (.text s))
  | .exec s => Strings.allowed s

inductive Verified : Program → Prop where
  | inherited {p : Probe} : p.Done t → Verified (.inheritValue p)
  | constructed : Installed → Created → Observations sample qs → Verified (.viaConstructor qs)
  | lineage : Installed → Observed origin (.isPrototypeOf f b) → Verified (.isPrototype f b)
  | prototypeTag : Installed →
      Tagging.Describes (classify initial.scope) initial.heap (.object prototype)
        (.normal (.primitive (.text s)),initial.heap) →
      Verified (.protoTag s)
  | receiverTag : Borrowed →
      Tagging.Describes (classify actual.2.scope) reassigned (.object sample.id)
        (.normal (.primitive (.text s)),reassigned) →
      Verified (.instanceTag s)
  | failed : Installed → Values.Text.Representable s →
      (∀ ops : RegExpUnit.Ops State, ∀ slots : RegExpCore.Slots,
        (slots prototype).isSome = (StringFlags.original initial.scope prototype).isSome →
        RegExpCore.exec ops slots initial.heap (.object prototype) (.primitive (.text s)) =
          some (.typeError,initial.heap)) → Verified (.exec s)

theorem verified (ok : check program = true) : Verified program := by
  cases program with
  | inheritValue p =>
    obtain ⟨t,proof⟩ := Probe.performed ok
    exact .inherited proof
  | viaConstructor qs => exact .constructed installed created (RegExpKind.observations ok)
  | isPrototype f b => exact .lineage installed (RegExpKind.observed ok)
  | protoTag s =>
    refine .prototypeTag installed ?_
    rw [← of_decide_eq_true ok]
    exact borrowed_prototype.2.2
  | instanceTag s =>
    refine .receiverTag borrowed ?_
    rw [← of_decide_eq_true ok]
    exact borrowed.invocation
  | exec s =>
    refine .failed installed (Strings.allowed_iff.mp ok) ?_
    intro ops slots same
    rw [installed.absent] at same
    cases h : slots prototype with
    | none => exact missing ops slots h _
    | some => rw [h] at same;cases same

end JsProof.Test262.RegExpHierarchy
