import Test262TemporalStyleCheckInvocation

/-!
Materialize nested arrays before constructing the temporal receiver. Allocation records carry stable indexed reads from each pair into the later for-of iterations. The flat spelling binds one string and supplies the literal numeric style.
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


def label (p : Part) := text (ascii (KeyPart.component p).name)
def cell (p : Part) := [label p,componentValue p]

inductive Cells (r : Realm) (pairs : Bool) :
    World S → List Part → List V → World S → Prop where
  | nil {start} : Cells r pairs start [] [] start
  | flat {start last item ps ys} : pairs = false → Cells r pairs start ps ys last →
      Cells r pairs start (item::ps) (label item::ys) last
  | pair {start mid last item ps ys id} : pairs = true →
      TemporalTypes.Literal r start (cell item) id mid → Cells r pairs mid ps ys last →
      Cells r pairs start (item::ps) (.object id::ys) last

def Exposed (w : World S) (pairs : Bool) (item : Part) (x : V) :=
  if pairs then ∃ a, x = .object a ∧ Available w a 2 0 (cell item)
  else x = label item

inductive Packed (w : World S) (pairs : Bool) : List Part → List V → Prop where
  | nil : Packed w pairs [] []
  | cons {item ps x ys} : Exposed w pairs item x → Packed w pairs ps ys →
      Packed w pairs (item::ps) (x::ys)

theorem Packed.keep (pack : Packed w pairs parts vs) (ext : w.extendsHeap t) :
    Packed t pairs parts vs := by
  induction pack with
  | nil => exact .nil
  | cons head _ ih =>
    refine .cons ?_ ih
    cases pairs with
    | false => exact head
    | true =>
      obtain ⟨a,eq,items⟩ := head
      exact ⟨a,eq,items.later ext⟩

theorem cells (r : Realm) (w : World S) (pairs : Bool) (parts : List Part) :
    ∃ vs t, Cells r pairs w parts vs t ∧ Packed t pairs parts vs ∧
      vs.length = parts.length ∧ w.extendsHeap t := by
  induction parts generalizing w with
  | nil => exact ⟨[],w,.nil,.nil,rfl,World.unchanged w⟩
  | cons x xs ih =>
    cases pairs with
    | false =>
      obtain ⟨vs,t,rest,seen,len,ext⟩ := ih w
      exact ⟨_,_,.flat rfl rest,.cons rfl seen,congrArg Nat.succ len,ext⟩
    | true =>
      obtain ⟨a,u,arr,vals,pres⟩ := TemporalTypes.literal (vs := cell x) r w (show 2 ≤ Arrays.maxLength by decide)
      obtain ⟨vs,t,rest,seen,len,ext⟩ := ih u
      exact ⟨_,_,.pair rfl arr rest,.cons ⟨a,rfl,vals.later ext⟩ seen,
        congrArg Nat.succ len,World.append pres ext⟩

def ReadItem (strict : Bool) (w : World S) (pairs : Bool) (p : Part) (x : V) :=
  Bound strict "option" (label p) ∧
  if pairs then
    ∃ a, x = .object a ∧ Reads w.heap a lengthKey (.primitive (.number (.ofNat 2))) ∧
      Reads w.heap a (indexKey 0) (label p) ∧ Reads w.heap a (indexKey 1) (componentValue p) ∧
      Bound strict "value" (componentValue p)
  else x = label p ∧ componentValue p = text (ascii "numeric")

theorem unpack {p : Part} {x : V} (strict : Bool) (h : Exposed w pairs p x)
    (shape : (pairs || decide (p = .day ∨ p = .month)) = true) : ReadItem strict w pairs p x := by
  refine ⟨bound _ _ _,?_⟩
  cases pairs with
  | false =>
    have alt : p = .day ∨ p = .month := of_decide_eq_true shape
    refine ⟨h,?_⟩
    cases alt with
    | inl he => subst p; rfl
    | inr he => subst p; rfl
  | true =>
    obtain ⟨a,eq,items⟩ := h
    obtain ⟨len,access⟩ := items.2 w (World.unchanged w)
    exact ⟨a,eq,len,access 0 _ rfl,access 1 _ rfl,bound _ _ _⟩

end JsProof.Test262.TemporalStyleCheck
