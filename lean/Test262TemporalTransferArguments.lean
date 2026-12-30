import Test262TemporalTransferSource

/-!
For an explicit Instant.toString option, allocate the bag and resolve
three missing properties through its prototype before the timeZone read.
Every method enters with the stored receiver's own brand.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTransfer
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Transfer (Method classify epoch ready suffix six)
open Objects.Temporal.ZoneString (Zone Verdict label)
open ISO.Bounds (zoneNS)
open GeneratorMeta (V key ascii)
open TemporalZone (Expected Form Action Zones)
open TemporalInvalid (text)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalInvalid (Realm)

def optionBag (r : Realm) (x : Text) : Object :=
  TemporalBrand.record r.toRealm "timeZone" (.text x) none

def got (w : World S) (j : ObjectId) (name : String) (out : V) :=
  ∀ call, Get call w.heap j (key name) (.object j) 2 (.normal out,w.heap)

def OptionReads (w : World S) (j : ObjectId) (x : Text) :=
  got w j "fractionalSecondDigits" .undef ∧ got w j "roundingMode" .undef ∧
  got w j "smallestUnit" .undef ∧
  IntrinsicOwn.Reads w.heap j (key "timeZone") (text x)

def Entered (m : Method) (w : World S) (i : ObjectId) (args : List V) :=
  ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots (.require m.owner) (.object i) args w.heap k = k i args w.heap

inductive Arguments (r : Realm) (i : ObjectId) (x : Text) (w : World S) :
    Method → World S → Prop where
  | construct : validInstant n = true → Arguments r i x w (.construct n) w
  | direct : m.constructor = false → m ≠ .format →
      Entered m w i [text x] → Arguments r i x w m w
  | options : w.heap.node j = none → t = w.push (optionBag r x) none →
      Entered .format t i [.object j] → OptionReads t j x → Arguments r i x w .format t

variable {S : Type} {w t u : World S} {r : Realm} {e : Endpoints} {m : Method}
  {s : Bool} {p : Program} {v : Option Payload} {i j : ObjectId} {x : Text}

theorem reads (clean : Clean r w) (node : w.heap.node j = some (optionBag r x)) :
    OptionReads w j x := by
  obtain ⟨o,parent,root,a,b,c⟩ := clean
  refine ⟨?_,?_,?_,?_⟩
  · exact fun _ => ⟨_,Search.parent node rfl rfl (.missing parent a root),Objects.Read.absent⟩
  · exact fun _ => ⟨_,Search.parent node rfl rfl (.missing parent b root),Objects.Read.absent⟩
  · exact fun _ => ⟨_,Search.parent node rfl rfl (.missing parent c root),Objects.Read.absent⟩
  · exact IntrinsicOwn.reads (w := true) (e := true) (c := true) node (Object.own_put _ _ _)

theorem arguments (x : Text) (src : Receiver r m v i w) (live : Live r e m w) :
    ∃ t, Arguments r i x w m t ∧ w.extendsHeap t := by
  by_cases use : m.constructor = false
  · by_cases str : m = .format
    · subst m
      obtain ⟨fresh,node,_,ext⟩ := World.push_state w (optionBag r x) none
      have ok := ((src.later ext).2 use).1.branded
      exact ⟨_,.options fresh rfl (fun _ k => Objects.Temporal.accepted ok _ _ k)
        (reads (live.preserved ext).clean node),ext⟩
    · exact ⟨_,.direct use str (fun _ k => Objects.Temporal.accepted (src.2 use).1.branded _ _ k),
        World.unchanged _⟩
  · have h := src.1
    cases m <;> first | exact False.elim (use rfl) | skip
    cases v with
    | none => exact ⟨_,.construct h,World.unchanged _⟩
    | some _ => cases h

end JsProof.Test262.TemporalTransfer
