import Test262TypedLocaleRealm

/-!
The checker computes element calls and conversions independently of the
locale's separator. Transfer their exact completion, call sites, count
and thrown object to the indexed-Get trace. A second call can start only
after a successful conversion of the first undefined result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Locale (Ran)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Lookup)
open TypedArrayBrands (Entry resolve)
open Conversion (toStringKey valueOfKey)
open TypedJoin (ReadFrom)

def present (x : Datum) := x ≠ .undef ∧ x ≠ .null
instance (x : Datum) : Decidable (present x) := by unfold present;infer_instance

def Fault.hook (f : Fault) (a : Input) : Hook := ⟨a.family,f.site,.fail f.later⟩

def attempt (p : Hook) (x y : Datum) : Option (Nat × Outcome Effect Text) := do
  let (first,t) ← piece p (initial p) x
  match first with
  | .normal s =>
    guard (s = ascii "undefined")
    return (2,← piece p t y)
  | .throwValue e => return (1,.throwValue e,t)
  | .typeError => none

def Caught (f : Fault) (xs : Column) (id : ObjectId) (h : Memory) : Prop :=
  h.extra.error = some id ∧ h.node id = some errorObject ∧
  h.extra.calls = f.expected ∧ h.extra.unexpected = false ∧
  h.extra.seen = (xs.take f.expected).map Objects.Value.primitive ∧
  h.extra.atSite = List.replicate f.expected f.site

instance (f : Fault) (xs : Column) (id : ObjectId) (h : Memory) :
    Decidable (Caught f xs id h) := by unfold Caught;infer_instance

def check (f : Fault) (a : Input) : Bool :=
  match a.cells with
  | [x,y] =>
    decide (present x ∧ present y ∧ f.expected = (if f.later then 2 else 1)) &&
      match attempt (f.hook a) x y with
      | some (work,.throwValue (.object id),t) => decide (work = f.expected ∧ Caught f a.cells id t)
      | _ => false
  | _ => false

variable {a : Input} {f : Fault} {s : Snapshot} {d x y : Datum} {p : Hook}
  {h t : Memory} {xs : Column} {i id : Nat} {sep : Text} {args : List V}

theorem reads (slots : Indexed s.record s.little s.bytes xs)
    (hit : atIndex xs i = some d) (ok : present d) :
    ArrayJoin.read ((ops p s).adapt args) h s.record.id i = piece p h d := by
  have target : (ops p s).base.get h s.record.id (Assign.indexKey i) =
      some (.normal (.primitive d),h) := slots i d hit _ _ h 1
  rw [TypedArrays.Locale.get target,element ok]

def Room (sep : Text) : Prop := (ascii "undefined").length + sep.length ≤ 9007199254740991

theorem attempted (live : s.record.length = some 2)
    (slots : Indexed s.record s.little s.bytes [x,y]) (left : present x) (right : present y)
    {work : Nat} (ok : attempt p x y = some (work,.throwValue (.object id),t))
    (room : Room sep) (args : List V) :
    Ran (ops p s) s.record (initial p) sep args (.throwValue (.object id),t) work := by
  obtain ⟨⟨first,u⟩,start,rest⟩ := unpack ok
  cases first with
  | typeError => cases rest
  | throwValue e =>
    change some (1,Completion.throwValue e,u) = _ at rest
    cases rest
    have step : Visits ((ops p s).adapt args) ⟨s.record.id,2,sep⟩ (initial p) 0 []
        (.throwValue (.object id),t) 1 :=
      TypedArrays.Locale.interrupted (show 0 < 2 by decide) rfl ((reads (i:=0) slots rfl left).trans start)
    exact .valid live step
  | normal val =>
    obtain ⟨_,guarded,tail⟩ := unpack rest
    unfold guard at guarded
    split at guarded
    · rename_i eq
      subst val
      obtain ⟨_,tail,done⟩ := unpack tail
      cases done
      refine .valid live (.more (b:=ascii "undefined") (t:=u) (show 0 < 2 by decide)
        (ArrayJoin.advance_iff.mpr ⟨[],ascii "undefined",rfl,?_,rfl⟩) ?_)
      · exact (reads (i:=0) slots rfl left).trans start
      · refine TypedArrays.Locale.interrupted (b:=ascii "undefined" ++ sep) (show 1 < 2 by decide) ?_
          ((reads (i:=1) slots rfl right).trans tail)
        exact ArrayJoin.append_iff.mpr ⟨room,rfl⟩
    · cases guarded

def Witnessed (f : Fault) (a : Input) (s : Snapshot) :=
  f.expected = (if f.later then 2 else 1) ∧
    ∃ id t, Caught f a.cells id t ∧
    ∀ sep, Room sep → ∀ args,
      Ran (ops (f.hook a) s) s.record (initial (f.hook a)) sep args
        (.throwValue (.object id),t) f.expected

theorem witnessed (ok : check f a = true) (live : s.record.length = some a.cells.length)
    (slots : Indexed s.record s.little s.bytes a.cells) : Witnessed f a s := by
  rw [check] at ok
  split at ok
  · rename_i x y pair
    obtain ⟨valid,test⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨left,right,cost⟩ := of_decide_eq_true valid
    split at test
    · rename_i work id t found
      obtain ⟨same,done⟩ := of_decide_eq_true test
      subst work
      refine ⟨cost,id,t,done,fun sep room args => ?_⟩
      rw [pair] at live slots
      exact attempted live slots left right found room args
    · cases test
  · cases ok
end JsProof.Test262.TypedLocale
