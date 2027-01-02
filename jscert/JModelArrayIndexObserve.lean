import JModelArrayIndexProperties
import Test262ArrayHiddenIndex

/-!
The string tested by the loop need not be the name of the installed
index. If it is, the assertion forces the accessor to be non-enumerable.
The data case reads the same key from two different starting objects,
and reads the receiver again without depending on the prototype.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.IndexLayout
open Test262 Objects Objects.Arrays
open ArrayLengthVM (Read read_iff)
open ArrayIndexVM (Installed installed_iff)
open Assign (indexKey)
open ArrayLengthRestore (Memory)
variable {p : ArrayHiddenIndex.Program} {q : ArrayPrototypeIndex.Program}

def Hidden (p : ArrayHiddenIndex.Program) :=
  ∃ h o ks, Installed ArrayHiddenIndex.hooks 4 p.initial 1 p.key (.bag 3) h ∧
    Query h 1 .owns o ∧ o.own p.key = some p.accessor ∧
    lengthOf o = some (p.index+1,true) ∧ Enumerated h 1 ks ∧
    ∀ k ∈ ks, k = p.query → (o.own (.string p.query)).isSome = false

theorem hidden_iff : Hidden p ↔ ArrayHiddenIndex.Verified p := by
  constructor
  · rintro ⟨h,o,ks,entry,query,own,len,walk,check⟩
    exact ⟨h,o,ks,installed_iff.mp entry,query_iff.mp query,own,len,enumerated_iff.mp walk,
      (membership walk).1,(membership walk).2,check⟩
  · rintro ⟨h,o,ks,entry,query,own,len,walk,_,_,check⟩
    exact ⟨h,o,ks,installed_iff.mpr entry,query_iff.mpr query,own,len,enumerated_iff.mpr walk,check⟩

theorem hidden_index (ok : Hidden p) (same : p.key = .string p.query) :
    p.enumerable.getD false = false ∧
      ∃ h ks, Installed ArrayHiddenIndex.hooks 4 p.initial 1 p.key (.bag 3) h ∧
        Enumerated h 1 ks ∧ ks.Nodup ∧ p.query ∉ ks := by
  obtain ⟨h,o,ks,entry,query,own,_,walk,check⟩ := ok
  rw [same] at own
  have missing : p.query ∉ ks := by
    intro present
    have no := check p.query present rfl
    rw [own] at no
    cases no
  exact ⟨Bool.eq_false_iff.mpr (fun yes => missing ((own_visible walk query.2 own).mpr yes)),
    h,ks,entry,walk,(membership walk).1,missing⟩

theorem hidden_file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    ArrayHiddenIndex.Pass mode src ↔
      Accepted sys s ArrayHiddenIndex.lexAll ArrayHiddenIndex.parse mode src Hidden :=
  Series.file fun _ => hidden_iff.symm

def Shadow (p : ArrayPrototypeIndex.Program) :=
  ∃ h o t, Setup false p.value p.index h ∧ Query h 1 .owns o ∧
    o.prototype = some 6 ∧ o.own (indexKey p.index) = some ArrayPrototypeIndex.own ∧
    lengthOf o = some (p.index+1,true) ∧
    Read ArraySize.inert h 6 (indexKey p.index) (.object 6) 3 (.normal (Barrier.value p.expected),h) ∧
    Read ArraySize.inert h 1 (indexKey p.index) (.object 1) 3 (.normal (.primitive .undef),h) ∧
    p.typeName = Assignments.ascii "undefined" ∧ Clean h p.index t

theorem shadow_iff : Shadow q ↔ ArrayPrototypeIndex.Verified q :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr setup_iff (and_congr query_iff (and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr read_iff (and_congr read_iff
        (and_congr_right fun _ => clean_iff))))

theorem data {h : Memory} {o : Object} {i : ObjectId} {k : Key}
    {v : Objects.Value} {w e c : Bool} (node : h.node i = some o)
    (own : o.own k = some (.data v w e c)) (call : Calls Unit) (receiver : Objects.Value)
    (more : Nat) : Read call h i k receiver (more+1) (.normal v,h) :=
  read_iff.mpr ⟨_,.own node own,.data⟩

theorem isolated (ok : Shadow q) :
    Barrier.value q.expected = Barrier.value q.value ∧
    ∃ h t, Setup false q.value q.index h ∧ Clean h q.index t ∧
      ∀ call receiver, Read call h 6 (indexKey q.index) receiver 1
          (.normal (Barrier.value q.value),h) ∧
        Read call h 1 (indexKey q.index) receiver 1 (.normal (.primitive .undef),h) ∧
        Read call t 1 (indexKey q.index) receiver 1 (.normal (.primitive .undef),t) := by
  obtain ⟨h,_,t,ready,_,_,_,_,expected,_,_,clean⟩ := ok
  obtain ⟨_,_,parent,child,old,new⟩ := descriptors ready
  have origin : Read ArraySize.inert h 6 (indexKey q.index) (.object 6) 3
      (.normal (Barrier.value q.value),h) := data parent old _ _ 2
  have eq := ArrayLengthVM.unique expected origin
  exact ⟨Objects.Completion.normal.inj (congrArg Prod.fst eq),h,t,ready,clean,
    fun call receiver => ⟨data parent old call receiver 0,data child new call receiver 0,
      data (clean.2.1.trans child) new call receiver 0⟩⟩

theorem prototype_file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {mode : Bool} {src : String} :
    ArrayPrototypeIndex.Pass mode src ↔
      Accepted sys s ArrayPrototypeIndex.lexAll ArrayPrototypeIndex.parse mode src Shadow :=
  Series.file fun _ => shadow_iff.symm

end JsProof.JSCert.Registered.IndexLayout
