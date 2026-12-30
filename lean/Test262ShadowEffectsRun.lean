import Test262ShadowEffectsArithmetic

/-!
Closures capture their own realm. The two observable lexical slots
are separate even when callbacks cross the boundary repeatedly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowEffects
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

inductive Body where
  | add
  | invokeThenMultiply
  | inspect (secret : Text)
  | write
  | invokeThenRead (x : Datum)
  | curry
  | product (x : Datum)
  deriving Repr, DecidableEq

abbrev V := Val Body
abbrev F := Fn Body

structure Cells where
  blue : Datum := .undef
  red : Datum := .undef
  calls : List Realm := []
  deriving Repr, DecidableEq

def Cells.read (s : Cells) (r : Realm) := if r = 0 then s.blue else s.red
def Cells.write (s : Cells) (r : Realm) (v : Datum) :=
  if r = 0 then {s with blue := v} else {s with red := v}

theorem lexical (s : Cells) (x : Datum) :
    (s.write 0 x).read 0 = x ∧ (s.write 0 x).read 1 = s.read 1 ∧
    (s.write 1 x).read 1 = x ∧ (s.write 1 x).read 0 = s.read 0 := ⟨rfl,rfl,rfl,rfl⟩

abbrev W := World Cells
abbrev Answer := End Cells V
abbrev Invoke := Call Body Cells

def record (w : W) (r : Realm) : W :=
  {w with state:={w.state with calls:=r::w.state.calls}}

def xValue : F → Datum
  | .closure _ _ (.inspect s) => .text s
  | _ => .undef

def checkRefs (i : Nat) (a b c : F) : V :=
  if (xValue a).truth then .num 1
  else if (xValue b).truth then .num 2
  else if (xValue c).truth then .num 3
  else if a.id = b.id then .num 4
  else if c.id = i then .num 5
  else .data (.flag true)

/-- An opaque membrane never reveals the target's properties. A function
crossing twice still receives a distinct identity on the second transfer. -/
theorem new_identity (i : Nat) (f g : F) (a b c : Realm) :
    checkRefs i (.wrapped a (i+1) f) (.wrapped b (i+2) f) (.wrapped c (i+3) g) =
      .data (.flag true) := by
  unfold checkRefs
  simp only [xValue, Datum.truth, Bool.false_eq_true, ite_false, Fn.id,
    Nat.ne_of_lt (Nat.lt_succ_self (i+1)), Nat.ne_of_gt
      (Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)))]

def arithmetic (op : Op) (x y : Datum) (w : W) : Option Answer :=
  (compute op x y).map (fun z => (.normal (.data z),w))

def product (k : Invoke) (w : W) (f : F) (a b c : Datum) : Option Answer := do
  let (result,t) ← k w f .undef [.data a,.data b]
  match result with
  | .thrown r e => some (.thrown r e,t)
  | .normal (.data d) => arithmetic .times d c t
  | _ => none

def run : Executor Body Cells := fun k w r i body _ args =>
  let s := record w r
  match body,args with
  | .add,[.data x,.data y] => arithmetic .plus x y s
  | .invokeThenMultiply,[.fn f,.data a,.data b,.data c] => product k s f a b c
  | .inspect _,[.fn a,.fn b,.fn c] => some (.normal (checkRefs i a b c),s)
  | .write,[.data d] =>
    let t := s.state.write r d
    some (.normal (.data (t.read r)),{s with state:=t})
  | .invokeThenRead d,[.fn f] => do
    let (result,t) ← k s f .undef [.data d]
    match result with
    | .thrown u e => some (.thrown u e,t)
    | .normal _ => some (.normal (.data (t.state.read r)),t)
  | .curry,[.data d] =>
    let (closed,t) := s.create r (.product d)
    some (.normal (.fn closed),t)
  | .product d,[.data y] => arithmetic .times d y s
  | _,_ => none

theorem run_stable : Stable run := by
  intro k j more w r i c self args out ok
  unfold run at ok ⊢
  dsimp only at ok ⊢
  split at ok <;> try exact ok
  · rename_i f b a z
    unfold product at ok ⊢
    obtain ⟨v,hit,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact Objects.Assign.bind_some_iff.mpr ⟨v,more _ _ _ _ _ hit,rest⟩
  · obtain ⟨v,hit,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact Objects.Assign.bind_some_iff.mpr ⟨v,more _ _ _ _ _ hit,rest⟩

end JsProof.Test262.ShadowEffects
