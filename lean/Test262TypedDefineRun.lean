import Test262TypedDefineRules

/-!
Connect the descriptor trace to actual indexed getters, including
zero-length probes. The ordinary fields used by propertyHelper do
not include canonical indices or any native accessor name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

open TypedRange (Sequence sequence)
open TypedGetter (Returned)
open TypedArrayStates (Layout)

def View (k : Family) (s : Style) (e : Element) (f : Factory) (le : Bool) (bytes : DataViews.Bytes) :=
  (source k s).snapshot e f le bytes

def Matched (h : Memory) (a : Snapshot) :=
  ∃ o, h.node 1 = some o ∧
    ∀ i, i ≤ 2 → o.own (Assign.indexKey i) = a.descriptor (.ofNat i)

theorem projected {k : Family} {s : Style} {e : Element} {f : Factory}
    {le : Bool} {bytes : DataViews.Bytes} {h : Memory}
    (built : Prepared (source k s) e f le bytes) (ends : Visible h (source k s).cells) :
    Matched h (View k s e f le bytes) := by
  obtain ⟨o,node,slots⟩ := ends
  refine ⟨o,node,fun i small => ?_⟩
  unfold View
  rw [slots i small,← built.matches,Sample.descriptor]
  have key := of_decide_eq_true (TypedSearch.checked i (Nat.lt_of_le_of_lt small (by decide)))
  have live : (source k s).detached = false := rfl
  rw [guard,ite_eq_left live]
  dsimp only [Bind.bind,Option.bind]
  rw [key.2.1]
  dsimp only
  rw [guard,ite_eq_left key.2.2]
  cases ByteConversions.atIndex (source k s).cells i <;> rfl

def EmptyReads (e : Element) (f : Factory) (a : Snapshot) :=
  Returned ((Request.via 0).layout e f) (.live (0*e.bytes)) .length (num 0) ∧
  ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call a h (Assign.indexKey 0) (.object a.record.id) fuel =
      some (.normal .undef,h)

theorem empty {k : Family} {s : Style} {e : Element} {f : Factory} {flags : Features}
    {le : Bool} {bytes : DataViews.Bytes} (zero : s.loop = true)
    (used : f ∈ factories .mutable flags) (built : Prepared (source k s) e f le bytes) :
    EmptyReads e f (View k s e f le bytes) := by
  have size : (View k s e f le bytes).record.length = some 0 := by
    have eq := built.length
    have len : (source k s).cells = [] := by
      simp only [source,zero,ite_true]
    rw [len] at eq
    exact eq
  refine ⟨(TypedGetter.via (n:=0) (flags:=flags) (by unfold TypedGetter.Small;decide)
    e used .length).2,fun S call h fuel => ?_⟩
  have tag := (TypedSearch.key_proof (i:=0) (by decide)).canonical
  refine (TypedArrayIndex.missing (a:=View k s e f le bytes) tag
    (TypedJoinGrowth.absent (i:=0) (by decide) ?_) h fuel).2.2 call _
  rw [size]
  exact Nat.not_lt_zero _

structure Executed (k : Family) (s : Style) (q : Key) (e : Element) (f : Factory)
    (le : Bool) (bytes : DataViews.Bytes) (t : Frame) : Prop where
  made : Prepared (source k s) e f le bytes
  ordinary : ∀ n, Classified (Name.ref q n) .ordinary ∧ (Name.ref q n).arrayIndex = none
  closed : s.onlyFixed = true → tracks f = false
  actions : Steps ⟨s,k,q⟩ (start k s) s.steps t
  visible : Matched t.heap (View k s e f le bytes)
  noIndex : s.loop = true → EmptyReads e f (View k s e f le bytes)

def Observed (k : Family) (s : Style) (q : Key) (e : Element) (f : Factory) :=
  ∀ le, ∃ bytes t, Executed k s q e f le bytes t

theorem observed {k : Family} {s : Style} {q : Key} {e : Element}
    {flags : Features} {half : Bool} {f : Factory}
    (family : k ≠ .all) (env : Environment flags) (ctor : e ∈ k.elements half)
    (used : f ∈ selected s flags) (name : available s q) (ok : preserves k s q = true) :
    Observed k s q e f := by
  intro le
  obtain ⟨factory,closed⟩ := eligible env used
  obtain ⟨bytes,made⟩ := TypedArrayIndex.prepared (flags:=flags)
    (s:=source k s) (k:=e) (half:=half) (f:=f) (valid family s) ctor factory le
  obtain ⟨t,ran,final⟩ := prepared ok
  exact ⟨bytes,t,made,nonnumeric name,closed,ran,projected made final,
    fun emptyView => empty (flags:=flags) emptyView factory made⟩
end JsProof.Test262.TypedDefine
