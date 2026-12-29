import ObjectIteratorZipOptions
import ObjectIteratorZipAcquire
import ObjectIteratorZipShape

/-!
Padding acquisition follows complete outer iteration. When exactly N
values have been consumed, close the padding iterator without asking for a
possible N+1st. A close failure drains the already acquired records.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

def protect {A : Type} (ops : Hooks S) (rs : List Record) :
    Outcome S A → Option (Outcome S A)
  | (.normal v,h) => some (.normal v,h)
  | (.throwValue e,h) => closeAll ops rs h (.throwValue e)
  | (.typeError,h) => closeAll ops rs h .typeError

theorem protected_error {A : Type} {ops : Hooks S} {rs : List Record} {h err}
    {out : Outcome S A} (ok : protect ops rs (abrupt err,h) = some out) :
    Unwound ops h (abrupt err) rs out ∧ out.1 = abrupt err := by
  have closed : Unwound ops h (abrupt err) rs out := by
    cases err <;> exact closeAll_iff.mp ok
  exact ⟨closed,closed.saved⟩

def fill (r : Record) (pad : Value := .undef) : Lane := ⟨some r,pad⟩
def unpadded (rs : List Record) : List Lane := rs.map fun r => fill r

def padLoop (ops : Hooks S) (it : Record) :
    List Record → Heap S → Option (Outcome S (List Lane))
  | [],h => close ops h it.iterator (.normal [])
  | r::rs,h => do
    let (n,t) ← step ops true it h
    match n with
    | .failed _ err => return (abrupt err,t)
    | .exhausted => return (.normal (unpadded (r::rs)),t)
    | .item v => return (← padLoop ops it rs t).map (List.cons (fill r v))

def pads (ops : Hooks S) (sym : SymbolId) (rs : List Record) (h : Heap S) :
    Option ObjectId → Option (Outcome S (List Lane))
  | none => some (.normal (unpadded rs),h)
  | some p => do
    let input ← iterable ops sym p h
    let result ← input.bind (fun it t => padLoop ops it rs t)
    protect ops rs result

def arrayLanes (ops : Hooks S) (sym : SymbolId) (fuel : Nat) (config : Config) (h : Heap S) :
    Option (Outcome S (List Lane)) := do
  let source ← iterable ops sym config.source h
  let opened ← source.bind (fun it t => collect ops sym it fuel [] t)
  opened.bind (fun rs t => pads ops sym rs t config.padding)

theorem unpadded_live (rs : List Record) : live (unpadded rs) = rs := by
  induction rs with
  | nil => rfl
  | cons r _ ih => exact congrArg (List.cons r) ih

theorem padding_live {ops : Hooks S} {it rs h xs t}
    (ok : padLoop ops it rs h = some (.normal xs,t)) : live xs = rs := by
  induction rs generalizing xs h with
  | nil =>
    obtain ⟨got,read,finish⟩ := close_iff.mp ok
    have closed : Unwound ops h (.normal []) [it] (.normal xs,t) :=
      .cons .nil ⟨got,read,finish⟩
    have same := closed.prior rfl
    cases same
    rfl
  | cons r rs ih =>
    obtain ⟨⟨m,u⟩,_,after⟩ := Assign.bind_some_iff.mp ok
    cases m with
    | failed loc err => cases err <;> cases after
    | exhausted => cases after; exact unpadded_live _
    | item v =>
      obtain ⟨⟨exit,s⟩,done,eq⟩ := Assign.bind_some_iff.mp after
      cases exit with
      | normal values =>
        cases eq
        exact congrArg (List.cons r) (ih done)
      | _ => cases eq

theorem padding_end {ops : Hooks S} {it h out} :
    padLoop ops it [] h = some out ↔ Closed ops h it.iterator (.normal []) out := close_iff

end JsProof.Objects.Iteration.Zip
