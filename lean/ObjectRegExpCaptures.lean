import ObjectRegExpReplace

/-! ECMA-262 (2025) §22.2.6.11 steps 15.g–i. Numbered captures
are fetched from the result object, one at a time, in the current
heap. Only undefined skips conversion to String. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReplace
open Values (Text)
open RegExpExec (Ops)
open Outcome (after Follows)

abbrev Capture := Option Text
abbrev Captures := List Capture

variable {S : Type} {ops : Ops S} {h : Heap S} {i : ObjectId}

def convert (ops : Ops S) (v : Value) (h : Heap S) : Option (Outcome S Capture) :=
  if v = .undef then some (.normal none,h)
  else after (Strings.toText ops.strings h v) fun s t => some (.normal (some s),t)

def Converted (ops : Ops S) (v : Value) (h : Heap S) (out : Outcome S Capture) :=
  if v = .undef then (Completion.normal none,h) = out
  else Follows (Strings.Coerced ops.strings h v .string ops.strings.codec.asText)
    (fun s t value => (Completion.normal (some s),t) = value) out

theorem convert_iff : convert ops v h = some out ↔ Converted ops v h out := by
  unfold convert Converted
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · exact Outcome.after_iff (fun _ => Strings.coerce_iff)
      fun _ _ => ⟨Option.some.inj,congrArg some⟩

theorem missing (ok : Converted ops v h (.normal none,t)) : v = .undef ∧ h = t := by
  unfold Converted at ok
  split at ok
  next yes => exact ⟨yes,congrArg Prod.snd ok⟩
  next =>
    cases ok with
    | normal _ eq => cases eq

def capture (ops : Ops S) (h : Heap S) (i n : Nat) :=
  after (RegExpExec.get ops h i (Assign.indexKey n)) (convert ops)

def Captured (ops : Ops S) (h : Heap S) (i n : Nat) :=
  Follows (RegExpExec.Read ops h i (Assign.indexKey n)) (Converted ops)

theorem capture_iff : capture ops h i n = some out ↔ Captured ops h i n out :=
  Outcome.after_iff (fun _ => RegExpExec.read_iff) fun _ _ => convert_iff

def gatherCaptures (ops : Ops S) (i : ObjectId) :
    Nat → Nat → Heap S → Option (Outcome S Captures)
  | 0,_,h => some (.normal [],h)
  | n+1,k,h =>
    after (capture ops h i k) fun a u =>
      after (gatherCaptures ops i n (k+1) u) fun xs t => some (.normal (a :: xs),t)

def CapturesRead (ops : Ops S) (i : ObjectId) :
    Nat → Nat → Heap S → Outcome S Captures → Prop
  | 0,_,h,out => (Completion.normal [],h) = out
  | n+1,k,h,out => Follows (Captured ops h i k)
      (fun a u => Follows (CapturesRead ops i n (k+1) u)
        (fun xs t result => (Completion.normal (a :: xs),t) = result)) out

theorem gatherCaptures_iff :
    gatherCaptures ops i n k h = some out ↔ CapturesRead ops i n k h out := by
  induction n generalizing k h out with
  | zero => exact ⟨Option.some.inj,congrArg some⟩
  | succ n ih =>
    rw [gatherCaptures,CapturesRead]
    exact Outcome.after_iff (fun _ => capture_iff)
      fun _ _ => Outcome.after_iff (fun _ => ih)
        fun _ _ => ⟨Option.some.inj,congrArg some⟩

theorem count (done : CapturesRead ops i n k h (.normal xs,t)) : xs.length = n := by
  induction n generalizing k h xs with
  | zero => rw [CapturesRead] at done;cases done;rfl
  | succ n ih =>
    rw [CapturesRead] at done
    cases done with
    | normal _ rest =>
      cases rest with
      | normal all eq =>
        cases eq
        exact congrArg Nat.succ (ih all)

end JsProof.Objects.RegExpReplace
