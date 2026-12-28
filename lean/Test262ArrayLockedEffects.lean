import Test262ArrayLockedFactory
import ObjectDefineProperty

/-!
The available descriptors are constructed as plain data objects.
Their conversion checks getter callability but never invokes the
getter. The array rejection and the Object and Reflect reports are
proved on the heap after descriptor conversion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum Reader)
open Assign (lengthKey indexKey)
open Assignment (Executes)
open Arrays (maxLength lengthDesc)
open Arrays.Locked (Ready Outside)
open Integrity (close)

open Arrays.Locked (realm)
open Objects.Properties (Field)

def Proposal.descriptor (p : Proposal) : Object :=
  let blank : Object := {prototype:=some 0}
  match p with
  | .generic => blank
  | .data v => blank.put Field.value.key (.fresh (.primitive v))
  | .getter _ => blank.put Field.getter.key (.fresh (.object 4))

def descriptorHooks {S : Type} (call : Calls S) : Objects.Properties.Hooks S :=
  ⟨call,fun _ i => decide (i = 4)⟩

def Proposal.heap {S : Type} (p : Proposal) (s : S) (o : Object) :=
  ((realm s (close o)).allocate p.descriptor).2

variable {S : Type} {o : Object} {n i : Nat}

theorem converted (s : S) (call : Calls S) (o : Object) (p : Proposal) :
    let h := p.heap s o
    Objects.Properties.toDescriptor (descriptorHooks call) h h.nodes.length (.object 5) =
      some (.normal p.fields,h) := by
  cases p <;> rfl

theorem cannot_define {k : Key} (absent : o.own k = none) (d : Objects.Properties.Fields) :
    Objects.Properties.define (close o) k d = none := by
  have missing : (close o).own k = none := absent
  rw [Objects.Properties.define,show (close o).extensible = false from rfl,missing,Objects.Properties.validate]
  split <;> rfl

theorem define_reports (ready : Ready o n) (later : n ≤ i) (index : i < maxLength)
    (s : S) (call : Calls S) (p : Proposal) (m : Objects.Properties.Method) :
    let h := p.heap s o
    Arrays.element (close o) n true (indexKey i) p.fields = none ∧
    Objects.Properties.defineProperty m (descriptorHooks call) h h.nodes.length
      (.object 2) (indexKey i) (.object 5) = some (m.result 2 false,h) ∧
    Get call h 2 lengthKey (.object 2) h.nodes.length (.normal (.primitive (.number (.ofNat n))),h) ∧
    h.node 2 = some (close o) ∧ (close o).own (indexKey i) = none := by
  have missing := ready.outside i later index
  have blocked := (Arrays.Locked.prohibited missing n true p.fields .undef).1
  refine ⟨blocked,?_,⟨_,.own (o:=close o) rfl ready.size,.data⟩,rfl,missing⟩
  rw [Objects.Properties.after_conversion (converted s call o p)]
  exact Objects.Properties.applyOne_iff.mpr
    (.reject (o:=close o) rfl (Objects.Properties.rejected_iff.mp (cannot_define missing p.fields)))

structure Refused (S : Type) (o : Object) (n i : Nat) : Prop where
  stopped : ∀ (v : V), Arrays.writeElement (close o) n true (indexKey i) v = (false,close o)
  absent : (close o).own (indexKey i) = none
  prevent : ∀ (s : S), Integrity.ordinary.prevent (realm s o) 2 = some (.normal true,realm s (close o))
  length : ∀ (s : S) (call : Calls S), let h := realm s (close o)
    Get call h 2 lengthKey (.object 2) h.nodes.length (.normal (.primitive (.number (.ofNat n))),h)
  reflect : ∀ (s : S) (call : Calls S) (v : V), let h := realm s (close o)
    Set call h 2 (indexKey i) v (.object 2) h.nodes.length (.normal false,h)
  assign : ∀ (s : S) (hooks : Compound.Property.Hooks S) (strict : Bool) (v : V),
    let h := realm s (close o)
    Executes (Arrays.Locked.actions hooks strict i v) h (Arrays.Locked.result strict v,h)
  define : ∀ (s : S) (call : Calls S) (p : Proposal) (m : Objects.Properties.Method),
    let h := p.heap s o
    Arrays.element (close o) n true (indexKey i) p.fields = none ∧
    Objects.Properties.defineProperty m (descriptorHooks call) h h.nodes.length
      (.object 2) (indexKey i) (.object 5) = some (m.result 2 false,h) ∧
    Get call h 2 lengthKey (.object 2) h.nodes.length (.normal (.primitive (.number (.ofNat n))),h) ∧
    h.node 2 = some (close o) ∧ (close o).own (indexKey i) = none

theorem refused (ready : Ready o n) (later : n ≤ i) (idx : i < maxLength) :
    Refused S o n i :=
  ⟨fun v => (Arrays.Locked.prohibited (ready.outside i later idx) n true {} v).2,
    ready.outside i later idx,fun s => Arrays.Locked.prevented s _,
    fun s call => ready.get_length call s,fun s call => ready.failed later idx call s,
    fun s hooks => ready.assigned later idx hooks s,define_reports ready later idx⟩
end JsProof.Test262.ArrayLocked
