import Test262RegExpCaptureResetSetup
import Test262RegExpArray

/-! Allocate the expected array only after RegExpBuiltinExec has
produced the actual result and the result variable is assigned.
Compare length and every present capture, including undefined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaptureReset
open Objects
open Values (Text Datum Number)
open StringScripts (World getter)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpExecArguments (read Saw saw)
open RegExpMatch (Resolved resolved resolve Lookup)
open RegExpArray (Pair Iterated loop compared Compared iterated)
open RegExpUnit (indexKey inputKey)

def entries (p : Program) : Arrays.Slots :=
  p.entries.map (fun d => some (.primitive d))

def expect (p : Program) (h : World) : Option (ObjectId × World) := do
  let o ← Arrays.literal (some 1) (entries p)
  return h.allocate o

def Expected (p : Program) (h : World) (i : ObjectId) (t : World) :=
  ∃ o, Arrays.literal (some 1) (entries p) = some o ∧ h.allocate o = (i,t) ∧
    h.node i = none ∧ t.node i = some o ∧ Arrays.lengthOf o = some (p.entries.length,true) ∧
    ∀ n, n < Arrays.maxLength → o.own (Assign.indexKey n) =
      (Arrays.slot (entries p) n).map Descriptor.fresh

theorem expected (ok : expect p h = some (i,t)) : Expected p h i t := by
  obtain ⟨o,lit,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  have size := (Arrays.literal_length lit).1
  rw [entries,List.length_map] at size
  exact ⟨o,lit,rfl,h.allocate_fresh o,h.node_allocate o,size,Arrays.literal_slot lit⟩

def result (p : Program) (i : ObjectId) : Lookup := ⟨globalId,key p.result,.object i⟩
def input (p : Program) : Lookup := ⟨globalId,key p.input,.primitive (.text p.subject)⟩

def lengths (h : World) (pair : Pair) (n : Nat) :=
  decide (n ≤ Arrays.maxLength) &&
    read h pair.expected Assign.lengthKey (.number (.ofNat n)) &&
    RegExpArray.compare h pair Assign.lengthKey

def inspect (p : Program) (i : ObjectId) (h : World) : Option World := do
  let t ← GlobalVar.place globalId h (key p.result) (.object i)
  guard ((result p i).check t)
  let (j,u) ← expect p t
  guard (lengths u ⟨i,j⟩ p.entries.length && loop u ⟨i,j⟩ 0 p.entries.length)
  guard (resolve u [result p i,input p] &&
    read u i indexKey (.number (.ofNat p.index)) &&
    read u i inputKey (.text p.subject))
  return u

def Inspected (p : Program) (i : ObjectId) (h u : World) :=
  ∃ t j, (∀ strict, GlobalVar.Placed globalId getter strict h (key p.result) (.object i) t) ∧
    (result p i).Read t ∧ Expected p t j u ∧ Compared u ⟨i,j⟩ Assign.lengthKey ∧
    Iterated u ⟨i,j⟩ p.entries.length 0 ∧ Resolved u [result p i,input p] ∧
    Saw u i indexKey (.number (.ofNat p.index)) ∧ Saw u i inputKey (.text p.subject)

theorem inspected (ok : inspect p i h = some u) : Inspected p i h u := by
  obtain ⟨t,wrote,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,varRead,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,w⟩,arr,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,next,rest⟩ := Assign.bind_some_iff.mp rest
  cases rest
  obtain ⟨sizes,all⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded first)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp sizes
  obtain ⟨small,count⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨fields,subject⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded next)
  obtain ⟨paths,offset⟩ := Bool.and_eq_true_iff.mp fields
  exact ⟨t,j,GlobalVar.placed getter wrote,Lookup.read (GeneratorMeta.guarded varRead),
    expected arr,compared b,
    iterated (of_decide_eq_true small) (saw count) (Nat.zero_add _) all,
    resolved paths,saw offset,saw subject⟩

end JsProof.Test262.RegExpCaptureReset
