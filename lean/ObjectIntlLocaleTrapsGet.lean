import ObjectIntlLocaleTrapsWalk
import ObjectArrayDenseTrace
import ObjectEnumerateOrdinary

/-!
Object.keys snapshots the target in integer-index order. Its own
length key is enumerable. It must be found even though the get trap saw
length first. The callback uses dense Array.prototype.indexOf.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleTraps
open Canonical.Effect (Log Memory)
open Assign (indexKey lengthKey)
open ArrayCallback.Dense (buffer)
set_option exponentiation.threshold 4096

def output (m : Method) := keys (path m)
def snapshot := target.ownKeys.filterMap (Enumerate.visible target)

def checkedKeys : List Value := [indexKey 1,indexKey 3,indexKey 5,indexKey 7,lengthKey].map keyValue

def traceHeap (m : Method) : Memory :=
  ((memory m (path m)).allocate (buffer (some 1) (output m))).2

def observed (v : Value) :=
  ArraySearch.invoke (ArrayCallback.Dense.base Canonical.Effect.reject)
    (traceHeap .read) ⟨.indexOf,.object 9,v,none⟩ 5

def found (v : Value) :=
  match observed v with
  | some (.normal x,_) =>
    !ArraySearch.equal .indexOf x (.primitive (.number (.ofInt (-1))))
  | _ => false

theorem lookups : checkedKeys.all found = true := by rfl

def Checks :=
  ∀ (S : Type) (h : Heap S) call fn proto,
    let (i,t) := h.allocate (buffer proto checkedKeys)
    ArrayCallback.Executes (ArrayCallback.Dense.ops call fn found) t
      (ArrayCallback.Dense.request i fn)
      ⟨.normal .undef,t,ArrayCallback.Dense.events i fn 0 checkedKeys⟩

structure GetResults : Prop where
  order : output .read = [lengthKey,indexKey 1,indexKey 3,indexKey 5,indexKey 7].map keyValue
  enumerable : snapshot = checkedKeys
  collect : ∀ factory call box,
    Enumerate.run (Enumerate.ordinary factory call box) (initial .read)
      (.enumerable .keys) (.object 3) =
    Enumerate.observed (initial .read) factory checkedKeys
      (.effect (.keys 3 (.normal target.ownKeys))::Enumerate.queries target 3 target.ownKeys)
  callbacks : Checks
  different : snapshot ≠ output .read
  every : ∀ v ∈ snapshot, found v = true

theorem getResults : GetResults := by
  have order : snapshot = checkedKeys := by rfl
  refine ⟨rfl,order,?_,?_,?_,?_⟩
  · intro factory call box
    rw [← order]
    exact Enumerate.keys (o:=target) rfl
  · intro S h call fn proto
    exact ArrayCallback.Dense.executes call fn (h.node_allocate (buffer proto checkedKeys))
      (by decide) lookups
  · rw [order]
    intro bad
    cases bad
  · rw [order]
    exact (Values.checked_all ..).mp lookups

end JsProof.Objects.Intl.LocaleTraps
