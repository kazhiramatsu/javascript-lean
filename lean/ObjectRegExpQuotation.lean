import ObjectRegExpDisplay

/-! ECMA-262 (2025) §22.2.6.13.1 steps 4 and 5. A source
renderer can choose any equivalent spelling. Its delimited result
must be a complete literal with the same matcher behavior. The
renderer and parser are functions, so repeating a query cannot pick
a different spelling within an implementation. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpQuotation
open Values (Text)
open RegExpDisplay (Original Render)

def wrap (source flags : Text) : Text := ([47] ++ source) ++ (47 :: flags)

structure Implementation (α : Type) where
  render : Render
  parse : Text → Option α

variable {α : Type}
def Implementation.program (m : Implementation α) (x : Original) :=
  wrap (m.render x) x.flags

def Implementation.evaluate (m : Implementation α) (allow : Text → Bool) (s : Text) :=
  if allow s then m.parse s else none

structure Admitted (same : α → α → Prop) (m : Implementation α)
    (x : Original) (p q : α) : Prop where
  source : Strings.allowed (m.render x) = true
  program : Strings.allowed (m.program x) = true
  parsed : m.parse (m.program x) = some q
  agrees : same p q

variable {same : α → α → Prop} {m : Implementation α} {x : Original} {p q : α}

theorem Admitted.policy (a : Admitted same m x p q) (allow : Text → Bool) :
    m.evaluate allow (m.program x) = some q ↔ allow (m.program x) = true := by
  rw [Implementation.evaluate,a.parsed]
  cases allow (m.program x) with
  | false => exact ⟨fun z => (by cases z),fun z => (by cases z)⟩
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem denied (m : Implementation α) (blocked : allow s = false) :
    m.evaluate allow s = none := by rw [Implementation.evaluate,blocked];rfl

theorem Admitted.unique (a : Admitted same m x p q) (b : Admitted same m x p r) :
    q = r := Option.some.inj (a.parsed.symm.trans b.parsed)

theorem admitted (same : α → α → Prop) (m : Implementation α) (x : Original)
    (reflexive : same p p) (ok : (Strings.allowed (m.render x) && Strings.allowed (m.program x)) = true)
    (parsed : m.parse (m.program x) = some p) : Admitted same m x p p :=
  let size := Bool.and_eq_true_iff.mp ok
  ⟨size.1,size.2,parsed,reflexive⟩

end JsProof.Objects.RegExpQuotation
