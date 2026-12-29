import Test262TypedSetEffectsRead

/-!
Getter calls inspect the partial destination or update data properties
of the source in the current heap. An exception keeps the updated heap.
Observations retain the exact edit history visible at the call site.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)


open TypedSetGate (isBig)
open TypedSetGate.Id (first obj thrower valueOf)
open TypedSetStore (Edit Edits image)
open TypedSetGate.Read (create literal endOf)
open TypedSetGate (ordinary errorObject)

structure Observation where
  index : Nat
  edits : Edits

inductive Raised where
  | getter (index : Nat)
  | conversion
  deriving DecidableEq

structure Trace where
  error : Option (ObjectId × Raised) := none
  observations : List Observation := []
  beforeCut : Option Edits := none
  called : Bool := false
  after : Bool := false
  bad : Bool := false

abbrev State := TypedSetStore.State Trace
abbrev Memory := Heap State

def descriptor (v : V) := Descriptor.fresh v

def keyOf (n : Nat) := 10+n

def Source.object (s : Source) : Object :=
  let base := ordinary.put lengthKey (.fresh (num s.size))
  let fields := s.fields.foldl (fun o (i,x) => o.put (indexKey i) (descriptor x)) base
  s.getters.foldl (fun o (i,_) => o.put (indexKey i) (.accessor (some (keyOf i)) none false false)) fields

def initial (p : Program) : Memory :=
  let convert := ordinary.put Conversion.valueOfKey (.fresh (.object thrower))
  let fresh := [{},ordinary,ordinary,p.source.object,convert,ordinary,ordinary,
    ordinary,ordinary,ordinary] ++ List.replicate 10 ordinary
  ⟨fresh,{data:={}}⟩

def emit (h : Memory) (t : Trace) : Memory := {h with extra:={h.extra with data:=t}}

def bad (h : Memory) : Outcome State V := (.typeError,emit h {h.extra.data with bad:=true})

def raised (h : Memory) (reason : Raised) : Outcome State V :=
  let (id,t) := h.allocate errorObject
  (.throwValue (.object id),emit t {t.extra.data with error:=some (id,reason)})

def reject : Calls State := fun _ _ _ h => bad h

def assign (h : Memory) : List (Nat × Datum) → Option Memory
  | [] => some h
  | (i,d)::more => do
    let (.normal true,t) ← Objects.set reject h obj (indexKey i) (.primitive d)
      (.object obj) h.nodes.length | none
    assign t more

inductive Updated : Memory → List (Nat × Datum) → Memory → Prop where
  | done : Updated h [] h
  | next : Objects.set reject h obj (indexKey i) (.primitive d) (.object obj) h.nodes.length =
      some (.normal true,t) → Updated t more out → Updated h ((i,d)::more) out

theorem assigned {h t : Memory} {xs : List (Nat × Datum)}
    (ok : assign h xs = some t) : Updated h xs t := by
  induction xs generalizing h with
  | nil => cases ok;exact .done
  | cons first _ ih =>
    obtain ⟨i,d⟩ := first
    rw [assign] at ok
    obtain ⟨⟨c,_⟩,wrote,ok⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal y =>
      cases y with
      | true => exact .next wrote (ih ok)
      | false => cases ok
    | _ => cases ok

def find : List (Nat × Hook) → ObjectId → Option (Nat × Hook)
  | [],_ => none
  | (i,op)::more,id => if id = keyOf i then some (i,op) else find more id

def fire (h : Memory) (i : Nat) : Hook → Outcome State V
  | .fail => raised h (.getter i)
  | .observe j x =>
    let seen := h.extra.data.observations ++ [⟨j,h.extra.edits⟩]
    (.normal (.primitive x),emit h {h.extra.data with observations:=seen})
  | .rewrite xs x =>
    match assign h xs with
    | none => bad h
    | some t => (.normal (.primitive x),t)
  | .cut =>
    if h.extra.detached then bad h
    else
      let t := {h.extra.data with beforeCut:=some h.extra.edits}
      (.normal .undef,{h with extra:={h.extra with detached:=true,data:=t}})
  | .mark x => (.normal (.primitive x),emit h {h.extra.data with called:=true,after:=h.extra.detached})

def call (p : Program) : Calls State := fun fn self args h =>
  if args ≠ [] then bad h
  else if fn = thrower ∧ self = .object first then raised h .conversion
  else if self = .object obj then
    match find p.source.getters fn with
    | some (i,op) => fire h i op
    | none => bad h
  else bad h

def hooks (p : Program) : TypedSetStore.Hooks Trace where
  call := call p
  callable v := decide (v = .object thrower)

def ops (p : Program) := TypedSetStore.ops p.family p.initial.length (hooks p)

def Program.context (p : Program) : Context :=
  ⟨target,.object obj,p.offset⟩

theorem after_cut (h : Memory) (live : h.extra.detached = false) (i : Nat) :
    ∃ t, fire h i .cut = (.normal .undef,t) ∧ t.extra.detached = true ∧
      t.extra.edits = h.extra.edits ∧ t.extra.data.beforeCut = some h.extra.edits := by
  rw [fire,live]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem after_rewrite {h t : Memory} {i : Nat} {more : List (Nat × Datum)}
    {x : Datum} {v : V} (ok : fire h i (.rewrite more x) = (.normal v,t)) :
    v = .primitive x ∧ Updated h more t := by
  rw [fire] at ok
  cases run : assign h more with
  | none => rw [run] at ok;cases ok
  | some u => rw [run] at ok;cases ok;exact ⟨rfl,assigned run⟩
end JsProof.Test262.TypedSetEffects
