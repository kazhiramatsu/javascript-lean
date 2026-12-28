import ObjectRegExpNamedRun
import ObjectRegExpReferenceNames

/-! §22.2.2.7.2. A not-yet-set backreference invokes its
continuation without moving the cursor. Every candidate start
resets the capture list, so a leading forward reference is a
semantic no-op even on retries and in Unicode mode. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLink
open Values (Text)
open RegExpCore (Cursor Continue Matcher sequence initial)
open RegExpContext (Term Modes compile reference unset walk)

theorem untouched (x : Cursor) (k : Continue) (unsetSlot : x.slot n = none)
    (s : Text) (m : Modes) (p : Term) :
    compile s m (.seq (.back n) p) x k = compile s m p x k :=
  unset unsetSlot m.fold (fun y => compile s m p y k)

theorem retry (s : Text) (m : Modes) (p : Term) (n : Nat) (sticky : Bool)
    (i : Nat) (rest : Text) :
    walk (compile s m (.seq (.back n) p)) sticky i rest =
      walk (compile s m p) sticky i rest := by
  induction rest generalizing i with
  | nil =>
    rw [walk,walk,untouched _ _ rfl]
  | cons c cs ih =>
    rw [walk,walk,untouched _ _ rfl]
    cases compile s m p (initial i (c :: cs)) some with
    | none => rw [ih]
    | some => rfl

def prepend (n : Nat) (p : RegExpNamedContext.Program) : RegExpNamedContext.Program := {p with body := .seq (.back n) p.body}

theorem unchanged (n : Nat) (p : RegExpNamedContext.Program) (s : Text) :
    (prepend n p).find s = p.find s := by
  dsimp only [RegExpNamedContext.Program.find,prepend]
  rw [retry]

theorem mismatch {x : Cursor} (hit : x.slot n = some (u :: cs)) (next : x.rest = v :: tail)
    (different : u ≠ v) (k : Continue) : reference false n x k = none := by
  rw [reference,hit]
  change (RegExpContext.consume false (u :: cs) x).bind k = none
  rw [RegExpContext.consume,next]
  change (if u = v then _ else none : Option Cursor).bind k = none
  rw [ite_eq_right different]
  rfl

end JsProof.Objects.RegExpLink
