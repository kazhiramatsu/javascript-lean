import Test262TypedFromEditLaws
import Test262TypedGetterObserve
import ObjectTypedRegionLaws

/-!
The input snapshot is exhausted before the call returning the target.
Check the mapper's complete argument pairs, the position of each effect
relative to writes, the dynamic post-effect capacity and each assigned
number. Final observations refer to the returned object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity Witness)
open TypedStaticEdit (Image Painted Edited)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open Iteration
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (iteratorKey ordinary symbol)

open TypedStaticGate.Id (src ctor record iter next openIt typed fromFn list root customProto)

def Config.project (q : Config) : TypedArrayStates.Layout := ⟨.int8,0,q.count⟩

def Program.construct (p : Program) : TypedArrays.Region.Input Unit :=
  ⟨.int8,0,p.maximum.isNone,fun h => (.ok 0,h),none,fun _ => .live p.start⟩

def Created (p : Program) :=
  TypedArrays.Region.Constructed p.construct p.config.target ()
    (.ok (p.zero.snap (p.config.layout false)).record,())

theorem created (p : Program) : Created p := by
  obtain ⟨n,m,src,xs,k,d,c,l,f⟩ := p
  cases m with
  | some _ =>
    exact .aligned (start:=0) rfl (Nat.zero_mod _)
      (.omitted rfl (.success rfl (.auto rfl (Nat.zero_le _))))
  | none =>
    have div : (n-0)/Element.int8.bytes = n := by
      rw [Nat.sub_zero]
      exact Nat.div_one _
    refine .aligned (start:=0) rfl (Nat.zero_mod _)
      (.omitted rfl (.success rfl ?_))
    change TypedArrays.Region.Extent .int8 true 0 n none (.ok (some n))
    have auto := TypedArrays.Region.Extent.implicit (e:=.int8) (fixed:=true)
      rfl (Nat.mod_one n) (Nat.zero_le n)
    rw [div] at auto
    exact auto

def Change.effect (c : Change) : Capacity := match c.next with
  | none => .detached
  | some k => .live k

def Program.rule (p : Program) : Change := ⟨p.trigger,p.delta,p.change⟩

def schedule (c : Change) : Nat → Capacity → List Nat → List Event
  | _,_,[] => []
  | i,cap,x::xs =>
    let hit := x = c.trigger
    let after := if hit then c.effect else cap
    let edit := if hit then [Event.edited c.next] else []
    .mapped .undef [number x,number i] ::
      (edit ++ .written i (number (x+c.delta)) after :: schedule c (i+1) after xs)

def Program.order (p : Program) : List Event :=
  [.opened] ++ p.values.map (fun x => .advanced (some (number x))) ++
    [.advanced none,.built [number p.values.length]] ++
    schedule p.rule 0 (.live p.start) p.values

def first (q : Config) (le : Bool) (a : Image) (want : Option Nat) :=
  match want with
  | none => true
  | some v => decide ((a.snap (q.layout le)).descriptor (.ofNat 0) =
      some (Descriptor.fresh (number v)))

def Seen (q : Config) (le : Bool) (a : Image) (want : Option Nat) :=
  ∀ v, want = some v → ∀ (S : Type) (h : Heap S) fn fuel,
    TypedArrayIndex.fetch fn (a.snap (q.layout le)) h (indexKey 0) (.object q.target) fuel =
      some (.normal (number v),h)

theorem seen {q le a w} (ok : first q le a w = true) : Seen q le a w := by
  intro v someValue S h fn fuel
  subst w
  have desc : (a.snap (q.layout le)).descriptor (.ofNat 0) = some (Descriptor.fresh (number v)) :=
    of_decide_eq_true ok
  have route := (TypedSearch.key_proof (i:=0) (by decide)).canonical
  have found := TypedArrayIndex.Lookup.numeric (a:=a.snap (q.layout le))
    (h:=h) (fuel:=fuel) route
  rw [desc] at found
  exact TypedArrayIndex.fetch_iff.mpr ⟨_,found,.data⟩

def Length (q : Config) (a : Image) (n : Nat) :=
  TypedGetter.Returned q.project a.capacity .length (number n)

theorem length {q : Config} {le a n} (ok : Image.count a (q.layout le) = n) :
    Length q a n := by
  subst n
  exact TypedArrayStates.inherited_getter (result:=.returned (number _)) rfl

abbrev Completed (p : Program) (le : Bool) (z : End State) : Prop :=
  z.phase = .result ∧ z.status = .normal (.object p.config.target) ∧ z.heap.extra.bad = false ∧
    z.heap.extra.events.reverse = p.order ∧ z.heap.extra.dest.capacity = p.rule.effect ∧
    z.heap.extra.dest.count (p.config.layout le) = p.length

def checks (p : Program) (le : Bool) (z : End State) :=
  decide (Completed p le z) && first p.config le z.heap.extra.dest p.first

structure ResultFacts (p : Program) (le : Bool) (a b : Image) (z : End State) : Prop where
  setup : Prepared p le a b
  called : Runs p.config.context (ops p.config le) (initial p.config a b) .start z
  order : Completed p le z
  length : Length p.config z.heap.extra.dest p.length
  first : Seen p.config le z.heap.extra.dest p.first

def test (p : Program) (le : Bool) : Bool :=
  match prepare p le with
  | none => false
  | some (a,b) =>
    match invoke p le a b with
    | none => false
    | some z => checks p le z

theorem tested {p le} (ok : test p le = true) : ∃ a b z, ResultFacts p le a b z := by
  unfold test at ok
  cases ready : prepare p le with
  | none => rw [ready] at ok;cases ok
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [ready] at ok
    dsimp only at ok
    cases ran : invoke p le a b with
    | none => rw [ran] at ok;cases ok
    | some z =>
      rw [ran] at ok
      have success : checks p le z = true := ok
      obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp success
      have result := of_decide_eq_true lhs
      exact ⟨a,b,z,prepared ready,TypedArrays.Static.sound ran,result,
        length result.2.2.2.2.2,seen rhs⟩
end JsProof.Test262.TypedFromEdit
