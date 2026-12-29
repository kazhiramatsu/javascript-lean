import Test262TypedSetDetachSyntax

/-!
Ordinary conversion returns undefined after detaching one buffer.
The slot remains installed. Calls using a pre-detached view share the
heap left by the first exception. The forbidden length getter throws
a Test262Error if execution reaches it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetach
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

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetGate.Id (obj first typedSrc thrower valueOf root)
open TypedSetGate (ordinary errorObject)

structure State where
  detached : Bool := false
  count : Nat := 0
  accessed : Bool := false
  bad : Bool := false
  deriving DecidableEq

abbrev Memory := Heap State

def detach (h : Memory) : Memory :=
  {h with extra:={h.extra with detached:=true,bad:=h.extra.bad || h.extra.detached}}

def initial (p : Program) : Memory :=
  let convert := ordinary.put Conversion.valueOfKey (.fresh (.object valueOf))
  let source := TypedSetGate.Setup.source .lengthGetter
  let h : Memory := ⟨[{},ordinary,ordinary,source,convert,ordinary,ordinary,
    ordinary,p.origin.arrayValue,ordinary],{}⟩
  if p.moment = .before then detach h else h

def call : Calls State := fun fn self args h =>
  if fn = valueOf ∧ self = .object first ∧ args = [] then
    let t := detach h
    (.normal .undef,{t with extra:={t.extra with count:=t.extra.count+1}})
  else if fn = thrower ∧ self = .object obj ∧ args = [] then
    let (id,t) := h.allocate errorObject
    (.throwValue (.object id),{t with extra:={t.extra with accessed:=true}})
  else (.typeError,{h with extra:={h.extra with bad:=true}})

def conversion : Conversion.Operations State where
  get h i k := get call h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object thrower ∨ v = .object valueOf)
  call h v self args := do
    let .object i := v | none
    return call i self args h

def scalar (x : Datum) (h : Memory) : Option (Outcome State Number) := do
  match ← TypedArrayWrite.scalar false x with
  | .normal (.number n) => return (.normal n,h)
  | .typeError => return (.typeError,h)
  | _ => none

def numberOf (h : Memory) (v : V) : Option (Outcome State Number) :=
  Outcome.after (TypedPrimitive.raw conversion Symbols.Constant.toPrimitive.id h v) scalar

def info (p : Program) (h : Memory) (i : ObjectId) :=
  if h.extra.detached ∧ i = p.side then none else TypedSetGate.info p.family p.start i

def ops (p : Program) : Ops State where
  has i := (TypedSetGate.info p.family p.start i).isSome
  info := info p
  calls := call
  toNumber := numberOf
  box h x := match x with
    | .object i => some (.normal i,h)
    | _ => none
  put _ _ _ _ := none
  copy _ _ _ _ _ := none

theorem after_valueOf (h : Memory) :
    call valueOf (.object first) [] h =
      (.normal .undef,{detach h with extra:={(detach h).extra with count:=h.extra.count+1}}) := rfl

theorem converted {h : Memory} {x : V} {out} (ok : numberOf h x = some out) :
    Outcome.Follows
      (fun answer => ∃ raw,
        Conversion.Exotic.Converts conversion Symbols.Constant.toPrimitive.id h (some .number) x raw ∧
        TypedPrimitive.datum raw = some answer)
      (fun d u z => scalar d u = some z) out :=
  (Outcome.after_iff (fun ⟨_,_⟩ => TypedPrimitive.raw_iff) (fun _ _ => Iff.rfl)).mp ok

theorem forbidden_access (p : Program) :
    ∃ id t, get call (initial p) obj lengthKey (.object obj) (initial p).nodes.length =
      some (.throwValue (.object id),t) ∧ t.extra.accessed = true := by
  unfold initial
  by_cases h : p.moment = .before
  · rw [ite_eq_left h];exact ⟨_,_,rfl,rfl⟩
  rw [ite_eq_right h];exact ⟨_,_,rfl,rfl⟩
end JsProof.Test262.TypedSetDetach
