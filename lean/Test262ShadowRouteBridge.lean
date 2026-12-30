import Test262ShadowEffectsArithmetic

/-!
Three disjoint global environments, with an optional intermediate wrapped
evaluator. Parse and transfer only primitive source text through that bridge.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowRoute
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

inductive Body where
  | bump | store | bridge
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev F := Fn Body
abbrev V := Val Body

inductive Request where
  | load | read | write (value : Datum) | create (body : Body)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Cells where
  outer : Datum
  first : Datum
  second : Datum
  saved : Option F := none
  deriving Repr, DecidableEq

def Cells.read (s : Cells) : Realm → Datum
  | 0 => s.outer
  | 1 => s.first
  | _ => s.second

def Cells.write (s : Cells) (r : Realm) (d : Datum) :=
  match r with
  | 0 => {s with outer:=d}
  | 1 => {s with first:=d}
  | _ => {s with second:=d}

theorem independent (s : Cells) (v : Datum) :
    (s.write 1 v).read 0 = s.read 0 ∧ (s.write 1 v).read 1 = v ∧
    (s.write 1 v).read 2 = s.read 2 ∧ (s.write 2 v).read 1 = s.read 1 ∧
    (s.write 2 v).read 0 = s.read 0 ∧ (s.write 2 v).read 2 = v :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev W := World Cells
abbrev Outcome := End Cells V

def evaluate (owner dest : Realm) (w : W) : Request → Option Outcome
  | .load => w.state.saved.map (fun f => transfer owner owner w (.fn f))
  | .read => some (transfer owner owner w (.data (w.state.read dest)))
  | .write d =>
    let s := {w with state:=w.state.write dest d}
    some (transfer owner owner s (.data d))
  | .create b =>
    let (f,s) := w.create dest b
    let s := match b with
      | .bump => {s with state:=s.state.write dest (ShadowEffects.asNum 0)}
      | .store => {s with state:={s.state.write dest (ShadowEffects.asNum 0) with saved:=none}}
      | .bridge => s
    some (transfer owner owner s (.fn f))

abbrev Decode := Text → Option Request
def run (decode : Decode) : Executor Body Cells := fun _ w r _ b _ args =>
  match b,args with
  | .bump,[] => do
    let d ← ShadowEffects.compute .plus (w.state.read r) (ShadowEffects.asNum 1)
    some (.normal (.data d),{w with state:=w.state.write r d})
  | .store,[.fn f] =>
    if r = 2 then some (.normal (.fn f),{w with state:={w.state with saved:=some f}}) else none
  | .bridge,[.data (.text s)] => do
    guard (r = 1)
    evaluate r 2 w (← decode s)
  | _,_ => none

theorem stable (d : Decode) : Stable (run d) := fun _ _ _ _ _ _ _ _ _ _ h => h

def relay (i : Nat) : F := .wrapped 0 (i+1) (.closure 1 i .bridge)
def bridge := relay 2

def via (nested : Bool) (w : W) (req : Request) :=
  if nested then (evaluate 1 2 w req).map (ShadowCall.returning 0)
  else evaluate 0 2 w req

theorem relayed {decoder : Decode} (chosen : decoder text = some req) (w : W) (n i : Nat) :
    invoke (run decoder) (n+2) w (relay i) .undef [.data (.text text)] = via true w req := by
  change (decoder text >>= evaluate 1 2 w).map (ShadowCall.returning 0) = _
  rw [chosen];rfl

theorem routed {decoder : Decode} (chosen : decoder text = some req) (w : W) (n i : Nat) :
    via true w req = some out ↔
      Applies (run decoder) (n+2) w (relay i) .undef [.data (.text text)] out := by
  rw [← relayed chosen w n i,invoke_iff]

def outer (a : Datum) : W := ⟨0,⟨a,.undef,.undef,none⟩⟩

def innerValues (a b c : Datum) : W := ⟨2,⟨a,b,c,none⟩⟩

def link := relay 0

def Writes (a b c d : Datum) :=
    let one := (outer a).state.write 1 b
    let two := innerValues a b c
    let three := innerValues a d c
    evaluate 0 1 (outer a) (.write b) = some (.normal (.data b),⟨0,one⟩) ∧
    evaluate 0 1 ⟨0,one⟩ (.create .bridge) = some (.normal (.fn link),⟨2,one⟩) ∧
    via true ⟨2,one⟩ (.write c) = some (.normal (.data c),two) ∧
    (two.state.read 0 = a ∧ evaluate 0 1 two .read = some (.normal (.data b),two) ∧
      via true two .read = some (.normal (.data c),two)) ∧
    evaluate 0 1 two (.write d) = some (.normal (.data d),three) ∧
    (three.state.read 0 = a ∧ evaluate 0 1 three .read = some (.normal (.data d),three) ∧
      via true three .read = some (.normal (.data c),three))

theorem written (a b c d : Datum) : Writes a b c d :=
  ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,rfl,⟨rfl,rfl,rfl⟩⟩

end JsProof.Test262.ShadowRoute
