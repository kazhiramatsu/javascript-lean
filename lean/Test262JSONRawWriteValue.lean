import ObjectJSONRawGrowth
import Test262JSONRaw

/-! Construct expression trees left to right with reserved identities.
The only operations that can introduce brands are calls to rawJSON.
Containers never gain the brand of a stored raw object. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONRawWrite
open Objects
open Objects.JSONRaw (State Coherent Grows reserve_growth commit_growth)
open Objects.Assign (bind_some_iff)
open GeneratorMeta (V ascii)
open Values (Datum Text)

inductive Expr where
  | plain (value : Datum)
  | raw (a : JSONRaw.Argument)
  | array (xs : List Expr)
  | record (xs : List (Text × Expr))
  deriving Repr, Lean.ToExpr

abbrev Eval := State → Expr → Option (V × State)

def cells (go : Eval) (s : State) : List Expr → Option (Arrays.Slots × State)
  | [] => some ([],s)
  | x::xs => do
    let (v,t) ← go s x
    let (vs,u) ← cells go t xs
    return (some v :: vs,u)

def fields (go : Eval) (s : State) (o : Object) :
    List (Text × Expr) → Option (Object × State)
  | [] => some (o,s)
  | (k,x)::xs => do
    guard (k != ascii "__proto__")
    let (v,t) ← go s x
    fields go t (o.put (.string k) (.fresh v)) xs

def blankArray := Arrays.build (some 1) 0 []
def blankObject := Reviver.fresh 0

def eval : Nat → Eval
  | 0,_,_ => none
  | _+1,s,.plain d => some (.primitive d,s)
  | _+1,s,.raw a => do
    let .made i t ← JSONRaw.invoke s a | none
    return (.object i,t)
  | n+1,s,.array xs => do
    let (i,t) := s.allocate blankArray
    let (vs,u) ← cells (eval n) t xs
    let o ← Arrays.literal (some 1) vs
    return (.object i,u.setNode i o)
  | n+1,s,.record xs => do
    let (i,t) := s.allocate blankObject
    let (o,u) ← fields (eval n) t blankObject xs
    return (.object i,u.setNode i o)

def Preserves (go : Eval) := ∀ s x v t, Coherent s → go s x = some (v,t) → Grows s t

theorem cells_grow {go} (keep : Preserves go) {xs s vs t} (start : Coherent s)
    (ok : cells go s xs = some (vs,t)) : Grows s t := by
  induction xs generalizing s vs with
  | nil => cases ok;exact .refl start
  | cons x xs ih =>
    rw [cells] at ok
    obtain ⟨⟨_,_⟩,head,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,tail,last⟩ := bind_some_iff.mp ok
    cases last
    have step := keep _ _ _ _ start head
    exact step.trans (ih step.coherent tail)

theorem fields_grow {go} (keep : Preserves go) {xs s o obj t} (start : Coherent s)
    (ok : fields go s o xs = some (obj,t)) : Grows s t := by
  induction xs generalizing s o with
  | nil => cases ok;exact .refl start
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    rw [fields] at ok
    obtain ⟨_,_,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,head,tail⟩ := bind_some_iff.mp ok
    have step := keep _ _ _ _ start head
    exact step.trans (ih step.coherent tail)

theorem grows (fuel : Nat) : Preserves (eval fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ ok;cases ok
  | succ n ih =>
    intro s expr v t valid ok
    cases expr with
    | plain => cases ok;exact .refl valid
    | raw =>
      rw [eval] at ok
      obtain ⟨out,made,last⟩ := bind_some_iff.mp ok
      cases out with
      | made =>
        cases last
        obtain ⟨xs,_,_,same,_,_⟩ := JSONRaw.source made
        have frame := Objects.JSONRaw.growth valid xs
        rw [same] at frame
        exact frame
      | _ => cases last
    | array =>
      rw [eval] at ok
      obtain ⟨⟨_,_⟩,children,ok⟩ := bind_some_iff.mp ok
      obtain ⟨o,_,last⟩ := bind_some_iff.mp ok
      cases last
      have saved := cells_grow ih (reserve_growth valid blankArray).coherent children
      exact (commit_growth valid saved o).2.2
    | record =>
      rw [eval] at ok
      obtain ⟨⟨o,_⟩,children,last⟩ := bind_some_iff.mp ok
      cases last
      have saved := fields_grow ih (reserve_growth valid blankObject).coherent children
      exact (commit_growth valid saved o).2.2

end JsProof.Test262.JSONRawWrite
