import Test262TypedSetGateSyntax
import ObjectOutcomeTrace
import ObjectArrayCreate

/-!
The ordinary source, Object.prototype.valueOf and both throw sites
are disjoint. The primitive fallback observes its original receiver.
The gate profile has no operation for completing a transfer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGate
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
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

inductive Event where
  | inherited (receiver : V)
  | fail (receiver : V)
  deriving DecidableEq, Repr

structure State where
  effects : List Event := []
  error : Option ObjectId := none
  bad : Bool := false

abbrev Memory := Heap State

def ordinary : Object := {prototype:=some Id.root}
def errorObject : Object := {prototype:=some Id.errorProto}

def Setup.source : Setup → Object
  | .lengthGetter => ordinary.put lengthKey (.accessor (some Id.thrower) none false false)
  | .lengthSymbol => ordinary.put lengthKey (.fresh (.symbol Id.symbol))
  | _ => ordinary

def conversion (first : Bool) : Object :=
  ordinary.put (if first then Conversion.valueOfKey else Conversion.toStringKey)
    (.fresh (.object Id.thrower))

def Setup.body (cfg : Setup) (first : Bool) :=
  match cfg with
  | .offset => conversion first
  | .nested => ordinary.put lengthKey (.fresh (.object (if first then Id.nested1 else Id.nested2)))
  | _ => ordinary

def Origin.arrayValue : Origin → Object
  | .array xs =>
    Arrays.build (some Id.root) xs.length (xs.map fun x => some (.primitive x))
  | _ => ordinary

def initial (cfg : Setup) (source : Origin) : Memory :=
  let root := ({} : Object).put Conversion.valueOfKey (.data (.object Id.valueOf) true false true)
  ⟨[root,ordinary,ordinary,cfg.source,cfg.body true,cfg.body false,conversion true,
    conversion false,source.arrayValue,ordinary],{}⟩

def Origin.value : Origin → V
  | .array _ => .object Id.array
  | .nullish b => if b then .primitive .null else .undef
  | .sample => target
  | .other _ => .object Id.typedSrc
  | .record i => .object i

def Call.context (c : Call) : Context := ⟨target,c.source.value,c.offset⟩

def emit (h : Memory) (event : Event) : Memory :=
  {h with extra:={h.extra with effects:=h.extra.effects ++ [event]}}

def bad (h : Memory) : Outcome State V := (.typeError,{h with extra:={h.extra with bad:=true}})

def call : Calls State := fun fn self args h =>
  if args ≠ [] then bad h
  else if fn = Id.valueOf then
    match self with
    | .object _ => (.normal self,emit h (.inherited self))
    | _ => bad h
  else if fn = Id.thrower then
    let (id,t) := (emit h (.fail self)).allocate errorObject
    (.throwValue (.object id),{t with extra:={t.extra with error:=some id}})
  else bad h

def coercion : Conversion.Operations State where
  get h i k := get call h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object Id.thrower ∨ v = .object Id.valueOf)
  call h v self args := do
    let .object i := v | none
    return call i self args h

def scalar (x : Datum) (h : Memory) : Option (Outcome State Number) := do
  match ← TypedArrayWrite.scalar false x with
  | .normal (.number n) => return (.normal n,h)
  | .typeError => return (.typeError,h)
  | _ => none

def toNumber (h : Memory) (v : V) : Option (Outcome State Number) :=
  Outcome.after (TypedPrimitive.raw coercion Symbols.Constant.toPrimitive.id h v) scalar

def box (h : Memory) : V → Option (Outcome State ObjectId)
  | .object i => some (.normal i,h)
  | .primitive .undef | .primitive .null => some (.typeError,h)
  | _ => none

def isBig : Family → Bool
  | .big => true
  | .numeric | .all => false

def Origin.typedCells : Origin → Option Column
  | .other xs => some xs
  | _ => none

def info (family : Family) (c : Call) (id : Nat) : Option Info :=
  if id = targetId then some ⟨c.initial.length,isBig family⟩
  else if id = Id.typedSrc then c.source.typedCells.map fun xs => ⟨xs.length,isBig family⟩
  else none

def ops (family : Family) (c : Call) : Ops State where
  has id := (info family c id).isSome
  info _ := info family c
  calls := call
  toNumber := toNumber
  box := box
  put _ _ _ _ := none
  copy _ _ _ _ _ := none

variable {h t : Memory} {x err : V} {family : Family} {c : Call}

theorem after_throw (raised : TypedPrimitive.raw coercion Symbols.Constant.toPrimitive.id h x =
    some (.throwValue err,t)) : toNumber h x = some (.throwValue err,t) := by
  rw [toNumber,Outcome.after,raised];rfl

theorem number_before {out} (ok : toNumber h x = some out) :
    Outcome.Follows
      (fun answer => ∃ raw,
        Conversion.Exotic.Converts coercion Symbols.Constant.toPrimitive.id h (some .number) x raw ∧
        TypedPrimitive.datum raw = some answer)
      (fun d u z => scalar d u = some z) out :=
  (Outcome.after_iff (fun ⟨_,_⟩ => TypedPrimitive.raw_iff) (fun _ _ => Iff.rfl)).mp ok

theorem noWrite {id start src i rest frame} :
    ¬ TypedArrays.Transfer.Step c.context (ops family c) h
      (.put id start src i rest x) t frame := by
  rintro ⟨answer,done,_⟩
  cases done

theorem noCopy {id start src i frame} :
    ¬ TypedArrays.Transfer.Step c.context (ops family c) h
      (.copy id start src i) t frame := by
  rintro ⟨answer,done,_⟩
  cases done
end JsProof.Test262.TypedSetGate
