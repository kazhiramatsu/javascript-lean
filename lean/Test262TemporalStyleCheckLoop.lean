import Test262TemporalStyleCheckTable

/-!
At each for-of step the outer array yields the exact inner array or option name. Resolve bindings, perform the asserted calls and advance in the resulting heap. The final length read closes the traversal.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStyleCheck
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm text)
open TemporalTypes (Available TypeErrorInfo)
open TemporalIntlCalendar (ErrorReady)
open TemporalLocaleFormat (Bag KeyPart LocaleArg Call Live Prepare componentValue)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalStringPrecision (Saved Bound bound)
open TemporalLex (Reader take word string)
open Objects.Temporal.LocaleFormat (Host Language Calendar Request Part Style)

variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {v : Payload}
  {f : Family} {c : Calendar} {env : Host} {i j a : ObjectId} {strict : Bool}
  {xs : List Probe} {p : Probe} {parts : List Part} {pairs : Bool} {vs : List V}
  {styles : List Choice} {n pos : Nat}


inductive Loop (strict : Bool) (env : Host) (r : Realm) (e : TypeErrorInfo) (v : Payload)
    (c : Calendar) (i : ObjectId) (pairs : Bool) (styles : List Choice) (a n : Nat) :
    World S → Nat → List Part → List V → World S → Prop where
  | done {last} : Reads last.heap a lengthKey (.primitive (.number (.ofNat n))) →
      Loop strict env r e v c i pairs styles a n last n [] [] last
  | more {start mid last ix x item ys rest} :
      Reads start.heap a lengthKey (.primitive (.number (.ofNat n))) → ix < n →
      Reads start.heap a (indexKey ix) x → ReadItem strict start pairs item x →
      Calls strict env r e v c i start (row styles item) mid →
      Loop strict env r e v c i pairs styles a n mid (ix+1) rest ys last →
      Loop strict env r e v c i pairs styles a n start ix (item::rest) (x::ys) last

def usable (v : Payload) (c : Calendar) (pairs : Bool) (styles : List Choice) (p : Part) : Bool :=
  (pairs || decide (p = .day ∨ p = .month)) && (row styles p).all (Probe.ok v c)

theorem loop (strict : Bool) (env : Host) (ready : Ready r e v.family w)
    (stored : Saved r w v i) (pack : Packed w pairs parts vs) (seen : Available w a n pos vs)
    (ok : parts.all (usable v c pairs styles) = true) :
    ∃ t, Loop strict env r e v c i pairs styles a n w pos parts vs t ∧ w.extendsHeap t := by
  induction parts generalizing pos vs w with
  | nil =>
    cases pack
    have eq : pos = n := seen.1
    rw [eq]
    exact ⟨_,.done (seen.2 _ (World.unchanged w)).1,World.unchanged w⟩
  | cons item ps ih =>
    cases pack with
    | @cons _ _ x ys head rest =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨shape,valid⟩ := Bool.and_eq_true_iff.mp ok.1
      obtain ⟨len,get⟩ := seen.2 _ (World.unchanged w)
      have lt : pos < n := by
        have h : pos + (ys.length+1) = n := seen.1
        rw [← h,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right ..)
      obtain ⟨mid,step,ext⟩ := calls strict env ready stored valid
      obtain ⟨t,tail,later⟩ := ih (ready.keep ext) (stored.keep ext) (rest.keep ext) (seen.next ext) ok.2
      exact ⟨_,.more len lt (get 0 _ rfl) (unpack strict head shape) step tail,World.append ext later⟩


def Prepared (r : Realm) (strict : Bool) (w : World S) (a : ObjectId) (vs : List V)
    (u : World S) : Start → Prop
  | .single _ => u = w
  | .loop pairs parts _ _ => ∃ m, Cells r pairs w parts vs m ∧
      TemporalTypes.Literal r m vs a u ∧ Bound strict "conflictingOptions" (.object a)

def Seen (w : World S) (a : ObjectId) (vs : List V) : Start → Prop
  | .single _ => True
  | .loop pairs parts _ _ => Packed w pairs parts vs ∧ Available w a vs.length 0 vs

theorem Seen.keep {s : Start} (seen : Seen w a vs s) (ext : w.extendsHeap t) :
    Seen t a vs s := by
  cases s with
  | single => trivial
  | loop => exact ⟨seen.1.keep ext,seen.2.later ext⟩

theorem prepare {s : Start} (strict : Bool) (r : Realm) (w : World S)
    (ok : s.ok v c = true) :
    ∃ a vs u, Prepared r strict w a vs u s ∧ Seen u a vs s ∧ w.extendsHeap u := by
  cases s with
  | single => exact ⟨0,[],w,rfl,True.intro,World.unchanged w⟩
  | loop pairs parts xs styles =>
    have small : parts.length ≤ Arrays.maxLength :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
    obtain ⟨vs,m,build,pack,len,ext⟩ := cells r w pairs parts
    rw [← len] at small
    obtain ⟨a,u,arr,items,next⟩ := TemporalTypes.literal r m small
    exact ⟨a,vs,u,⟨m,build,arr,bound _ _ _⟩,⟨pack.keep next,items⟩,World.append ext next⟩

end JsProof.Test262.TemporalStyleCheck
