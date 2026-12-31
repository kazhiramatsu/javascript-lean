import Test262SmTypedIncludesPoison
import Test262SmTypedAcrossBytes

/-!
The shell filter consults the base constructor of shared wrappers. Check a per-element image, retain all allowed initial NaN encodings and compose the constructor with the existing shared-buffer write relation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedData
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs)
open SmTypedShell (order)

-- The signed zeros and NaN in the second loop must survive storage.
-- Exactness is checked for the selected element kind only.
def acceptsKind (e : Element) (xs : Column) :=
  decide (xs.length ≤ 4096) && SmTypedAcross.fits e xs.length &&
  SmTypedClone.admissible e xs && decide (SmTypedInput.prepare e xs = some xs)

structure Admitted (e : Element) (xs : Column) : Prop where
  limit : xs.length ≤ 4096
  fit : Fits e xs.length
  exact : ValuesFit e xs
  prepared : SmTypedInput.Prepared e xs xs

theorem kind_iff : acceptsKind e xs = true ↔ Admitted e xs := by
  rw [acceptsKind,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    SmTypedAcross.fits_iff,SmTypedClone.cells_iff,decide_eq_true_eq,SmTypedInput.prepare_iff]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.limit,h.fit⟩,h.exact⟩,h.prepared⟩⟩

theorem fromLiteral (mem : c ∈ roster .any) (ok : Checked a) :
    Admitted c.element a.values :=
  ⟨ok.exact.small,ok.slots _,ok.exact.every _ (numeric mem).1,ok.exact.prepared (numeric mem).1⟩

theorem wrapped {c : Ctor} {xs : Column} (_mem : c ∈ roster .any)
    (ok : Admitted c.element xs) :
    Returned c xs donorTag (record c.element xs) := by
  obtain ⟨_,prior⟩ := ok.prepared.writes false
  have attached := SmTypedAcross.attach ok.limit ok.fit donorTag
  refine ⟨SmTypedAcross.instantiated _,SmTypedAcross.width ok.fit false,SmTypedAcross.offset _ _,
    fun _ => attached,?_,SmTypedAcross.width ok.fit _,?_,?_,?_⟩
  · intro yes; rw [finishAs,yes]; rfl
  · unfold finishAs; split
    · exact attached.length
    · exact prior.size
  · unfold finishAs; split <;> rfl
  · intro le h read
    cases share : c.shared with
    | false => exact ⟨h,.plain rfl (by rw [finishAs,share]; rfl) read⟩
    | true =>
      let b := SmTypedAcross.view c.element xs.length donorTag
      obtain ⟨t,writes⟩ := TypedArrayIndex.fill (w:=b) ok.exact.lane.1 le 0 h
      have apart : (record c.element xs).view.buffer ≠ b.view.buffer := by
        exact (show bufferId ≠ donorTag+1 by decide)
      obtain ⟨indexed,kept⟩ := SmTypedClone.written apart read ok.exact.lane.2 writes
      rw [finishAs,share]
      exact ⟨t,.wrapped rfl ⟨read,writes,indexed,apart,kept,SmTypedClone.observed writes⟩⟩

def physical (c : Ctor) (xs : Column) (le : Bool) (t : Bytes) : Snapshot :=
  ⟨{SmTypedAcross.source c xs with id:=targetId},le,t⟩

structure Constructed (c : Ctor) (xs : Column) : Prop where
  member : c ∈ roster .any
  allowed : Admitted c.element xs
  returned : Returned c xs donorTag (record c.element xs)
  helper : c.shared = true →
    HarnessSelf.equal (.object (SmTypedAcross.source c xs).view.buffer) (.object (donorTag+1)) = true

theorem construct (mem : c ∈ roster .any) (ok : Admitted c.element xs) : Constructed c xs :=
  ⟨mem,ok,wrapped mem ok,fun yes => (HarnessSelf.same_iff ..).mpr
    (congrArg Value.object ((wrapped mem ok).attach yes))⟩

structure Image (c : Ctor) (xs : Column) (le : Bool) (h t : Bytes) : Prop where
  copied : SmTypedAcross.Result (record c.element xs) (SmTypedAcross.source c xs) c.shared xs le h t
  stored : TypedSearch.Stored (physical c xs le t) xs

theorem Constructed.images (built : Constructed c xs) (le : Bool) :
    ∃ log, TypedColumn.Built false xs xs c.element .passthrough le log ∧
    DataViews.Admits DataViews.Update.word log ∧ ∀ pick, DataViews.Admits pick log →
      ∃ t, Image c xs le (DataViews.replay pick log) t := by
  obtain ⟨log,ready,native,read⟩ := SmTypedClone.reads built.allowed.prepared le
  refine ⟨log,ready,native,fun pick ok => ?_⟩
  obtain ⟨t,post⟩ := built.returned.bytes _ _ (read pick ok)
  refine ⟨t,post,built.returned.size,fun i x hit => ?_⟩
  have value := post.contents.1 i x hit
  rw [Nat.zero_add] at value
  exact value

def floating (e : Element) : Bool :=
  match e with
  | .float32 | .float64 | .float16 => true
  | _ => false

def floats : List Element := [.float32,.float64,.float16]
def selected := (roster .any).filter (fun c => floating c.element)

theorem selected_order :
    selected = [⟨.float32,false⟩,⟨.float64,false⟩,⟨.float16,false⟩,
      ⟨.float32,true⟩,⟨.float64,true⟩,⟨.float16,true⟩] := rfl

theorem selected_mem (mem : c ∈ selected) : c ∈ roster .any ∧ c.element ∈ floats := by
  obtain ⟨hit,flt⟩ := List.mem_filter.mp mem
  refine ⟨hit,?_⟩
  cases tag : c.element <;> rw [tag] at flt <;> first | decide | cases flt

theorem selected_base (_mem : c ∈ roster .any) :
    (match c.lookup with | some native => floating native.element | none => floating c.element) =
      floating c.element := by
  rw [SmTypedShell.predicate]
  cases h : c.shared && order.contains c.element <;> rfl

end JsProof.Test262.SmTypedData
