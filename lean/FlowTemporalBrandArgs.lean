import FlowTemporalBrandValue

/-!
Keep the identity of the array used by apply. The same length and index
must still be readable after each receiver allocation. The original
Loaded predicate alone only asks for some such array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBrandComposition
open Objects Objects.Temporal TemporalBrand
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalBrand.Realm} {s : Site} {strict : Bool} {global : Object}
  {p : TemporalBrand.Program} {v : V} {i : ObjectId}

inductive Arguments where
  | direct
  | array (address : ObjectId) (value : V)

def values : Arguments → List V
  | .direct => []
  | .array _ v => [v]

def Exact (w : World S) : Option Argument → Arguments → Prop
  | none,.direct => True
  | some _,.array i v =>
    Reads w.heap i Assign.lengthKey (num 1) ∧ Reads w.heap i (Assign.indexKey 0) v
  | _,_ => False

def Retained (w : World S) (arg : Option Argument) (args : Arguments) : Prop :=
  ∀ u, w.extendsHeap u → Exact u arg args

variable {arg : Option Argument} {args : Arguments}

theorem retain (keep : Retained w arg args) (pres : w.extendsHeap t) : Retained t arg args :=
  fun u later => keep u (World.append pres later)

def prepare (strict : Bool) (global : Object) (r : TemporalBrand.Realm) :
    Option Argument → Code S Arguments
  | none => .done .direct
  | some a =>
    (argument r a).bind fun v =>
      (allocate (TemporalBrand.singleton r v)).bind fun i =>
        seq (binding strict global "args" i) (.done (.array i v))

theorem pushed (r : TemporalBrand.Realm) (w : World S) (v : V) (a : Argument) :
    Retained (w.push (TemporalBrand.singleton r v) none) (some a)
      (.array w.heap.nodes.length v) := by
  let o := TemporalBrand.singleton r v
  intro t pres
  obtain ⟨_,node,_,_⟩ := World.push_state w o none
  have hit := (pres.2 _ _ node).1
  have length : o.own Assign.lengthKey = some (.data (num 1) true false false) := rfl
  have atZero : o.own (Assign.indexKey 0) = some (.fresh v) :=
    Arrays.build_slot _ _ (xs := [some v]) (by change 1 ≤ Arrays.maxLength; decide)
      (i := 0) (by decide)
  exact ⟨IntrinsicOwn.reads hit length,IntrinsicOwn.reads hit atZero⟩

theorem prepare_sound (ran : Runs sys (prepare strict global r arg) w args t) :
    Prepared strict r w arg (values args) t ∧ w.extendsHeap t ∧ Retained t arg args := by
  cases arg with
  | none =>
    cases ran
    exact ⟨.call,World.unchanged _,fun _ _ => trivial⟩
  | some a =>
    obtain ⟨v,m,ev,rest⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,alloc,last⟩ := Runs.bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := allocate_iff.mp alloc
    obtain ⟨_,bound,done⟩ := seq_iff.mp last
    obtain ⟨b,rfl⟩ := binding_iff.mp bound
    cases done
    have hit := argument_iff.mp ev
    have pushedState := World.push_state m (TemporalBrand.singleton r v) none
    exact ⟨.apply hit rfl pushedState.1 b,
      World.append (valid_argument hit).2 pushedState.2.2.2,pushed r m v a⟩

theorem prepare_ok (ok : safe arg = true) :
    ∃ args t, Runs sys (prepare strict global r arg) w args t := by
  cases arg with
  | none => exact ⟨_,_,.done⟩
  | some a =>
    obtain ⟨v,m,ev,_⟩ := evaluated r w (a := a) ok
    exact ⟨_,_,Runs.bind (argument_iff.mpr ev)
      (Runs.bind (allocate_iff.mpr ⟨rfl,rfl⟩)
        (Runs.bind (binding_ok _ _ _ _) .done))⟩

def loadArgs : Arguments → Code S Unit
  | .direct => .done ()
  | .array i v =>
    seq (slot i Assign.lengthKey (num 1)) (slot i (Assign.indexKey 0) v)

theorem arguments_ok (ok : Exact w arg args) :
    Runs sys (loadArgs args) w () w ∧ Loaded w arg (values args) := by
  cases arg <;> cases args with
  | direct => first | exact ⟨.done,rfl⟩ | cases ok
  | array =>
    first
    | exact ⟨Runs.bind (slot_ok ok.1) (slot_ok ok.2),_,_,rfl,ok⟩
    | cases ok

end JsProof.Test262.TemporalBrandComposition
