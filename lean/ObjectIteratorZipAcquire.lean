import ObjectIteratorZipClose
import ObjectIteratorFlattenable

/-!
Iterator.zip scans one synchronous outer iterable. The outer record is
closed on failure to acquire an inner iterator, after every previously
opened inner record. An outer step error closes only the inner records.
The finite budget bounds successful outer steps and is not a JS result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

def iterable (ops : Hooks S) (sym : SymbolId) (src : ObjectId) (h : Heap S) :
    Option (Outcome S Record) :=
  match Spread.acquire (operations ops true src sym) h with
  | .failed _ none _ => none
  | .failed _ (some e) t => some (abrupt e,t)
  | .ready r t => some (.normal r,t)

def collect (ops : Hooks S) (sym : SymbolId) (outer : Record) :
    Nat → List Record → Heap S → Option (Outcome S (List Record))
  | 0,_,_ => none
  | fuel+1,rs,h => do
    let (m,t) ← step ops true outer h
    match m with
    | .exhausted => return (.normal rs,t)
    | .failed _ err => closeAll ops rs t (abrupt err)
    | .item v =>
      let (opened,s) ← flattenable ops t sym v
      match opened with
      | .typeError => closeAll ops (outer::rs) s .typeError
      | .throwValue e => closeAll ops (outer::rs) s (.throwValue e)
      | .normal r => collect ops sym outer fuel (rs ++ [r]) s

inductive Collected (ops : Hooks S) (sym : SymbolId) (outer : Record) :
    List Record → Heap S → Nat → Outcome S (List Record) → Prop where
  | done (next : Moved ops true outer h (.exhausted,t)) :
      Collected ops sym outer rs h 1 (.normal rs,t)
  | stopped (next : Moved ops true outer h (.failed loc err,t))
      (closed : Unwound ops t (abrupt err) rs out) :
      Collected ops sym outer rs h 1 out
  | refused (next : Moved ops true outer h (.item v,t))
      (rejected : Flattened ops t sym v (abrupt err,s))
      (closed : Unwound ops s (abrupt err) (outer::rs) out) :
      Collected ops sym outer rs h 1 out
  | more (next : Moved ops true outer h (.item v,t))
      (openInner : Flattened ops t sym v (.normal r,s))
      (rest : Collected ops sym outer (rs ++ [r]) s steps out) :
      Collected ops sym outer rs h (steps+1) out

variable {ops : Hooks S} {sym : SymbolId} {outer : Record} {rs : List Record}
  {h : Heap S} {fuel count : Nat} {out : Outcome S (List Record)}

theorem Collected.run (proof : Collected ops sym outer rs h count out)
    (enough : count ≤ fuel) : collect ops sym outer fuel rs h = some out := by
  induction proof generalizing fuel with
  | done next =>
    cases fuel with
    | zero => cases enough
    | succ => rw [collect,next.run]; rfl
  | stopped next closed =>
    cases fuel with
    | zero => cases enough
    | succ => rw [collect,next.run]; exact closed.run
  | @refused _ _ _ err _ _ _ next rejected closed =>
    cases fuel with
    | zero => cases enough
    | succ =>
      rw [collect,next.run]
      dsimp only [bind,Option.bind]
      rw [flattenable_iff.mpr rejected]
      cases err <;> exact closed.run
  | more next opened _ ih =>
    cases fuel with
    | zero => cases enough
    | succ =>
      rw [collect,next.run]
      dsimp only [bind,Option.bind]
      rw [flattenable_iff.mpr opened]
      exact ih (Nat.le_of_succ_le_succ enough)

theorem collect_iff : collect ops sym outer fuel rs h = some out ↔
    ∃ n, n ≤ fuel ∧ Collected ops sym outer rs h n out := by
  refine ⟨?_,fun ⟨_,enough,proof⟩ => proof.run enough⟩
  induction fuel generalizing rs h with
  | zero => intro bad; cases bad
  | succ fuel ih =>
    rw [collect]
    intro ok
    obtain ⟨⟨m,t⟩,ran,cont⟩ := Assign.bind_some_iff.mp ok
    have advanced := step_iff.mp ran
    have one : 1 ≤ fuel + 1 := Nat.succ_le_succ (Nat.zero_le _)
    cases m with
    | exhausted => cases cont; exact ⟨_,one,.done advanced⟩
    | failed => exact ⟨_,one,.stopped advanced (closeAll_iff.mp cont)⟩
    | item v =>
      obtain ⟨⟨exit,s⟩,opened,after⟩ := Assign.bind_some_iff.mp cont
      have real := flattenable_iff.mp opened
      cases exit with
      | normal =>
        obtain ⟨n,bound,proof⟩ := ih after
        exact ⟨_,Nat.succ_le_succ bound,.more advanced real proof⟩
      | typeError => exact ⟨_,one,.refused (err := .typeError) advanced real (closeAll_iff.mp after)⟩
      | throwValue e => exact ⟨_,one,.refused (err := .thrown e) advanced real (closeAll_iff.mp after)⟩

theorem Collected.unique {k other} (a : Collected ops sym outer rs h count out)
    (b : Collected ops sym outer rs h k other) : out = other := by
  have x := a.run (Nat.le_add_right count k)
  have y := b.run (Nat.le_add_left k count)
  exact Option.some.inj (x.symm.trans y)

end JsProof.Objects.Iteration.Zip
