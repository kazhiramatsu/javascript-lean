import Test262TemporalBrandRealm

/-!
Apply first evaluates its receiver and argument-array reference. It
then reads length and index 0 from the original dense array. A throwing
Temporal operation cannot undo earlier constructor or receiver effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalBrand
open Objects Objects.Temporal
open GeneratorMeta (V key str num flag ascii)
open TemporalConstruct (Literal Input)
open IntrinsicOwn (Reads)

variable {S : Type}

def Constructed (r : Realm) (w : World S) (input : Input) (i : ObjectId) (t : World S) : Prop :=
  ∃ payload, input.evaluate = some payload ∧ input.Valid payload ∧
    w.create r.prototype payload = some (i,t) ∧ w.Created r.prototype payload i t

theorem constructed (r : Realm) (w : World S) {input : Input} (ok : input.evaluate.isSome = true) :
    ∃ i t, Constructed r w input i t ∧ w.extendsHeap t := by
  cases eval : input.evaluate with
  | none => rw [eval] at ok; cases ok
  | some p =>
    have valid := TemporalConstruct.valid eval
    obtain ⟨i,t,run,good⟩ := World.created w r.prototype valid.2.2.2
    exact ⟨i,t,⟨p,eval,valid,run,good⟩,good.2.2.2.2.2.2⟩

def record (r : Realm) (k : String) (x : Literal) (y : Option (String × Literal)) : Object :=
  let o := ({prototype := some r.objectProto} : Object).put (key k) (.fresh x.value)
  match y with
  | none => o
  | some (q,z) => o.put (key q) (.fresh z.value)

inductive Evaluated (r : Realm) (w : World S) : Argument → V → World S → Prop where
  | text : Evaluated r w (.text v) (.primitive (.text v)) w
  | recordValue : (Argument.record k x y).valid = true →
      Evaluated r w (.record k x y) (.object w.heap.nodes.length) (w.push (record r k x y) none)
  | instanceValue : Constructed r w p i t → Evaluated r w (.instanceValue p) (.object i) t

theorem evaluated (r : Realm) (w : World S) {a : Argument} (ok : a.valid = true) :
    ∃ v t, Evaluated r w a v t ∧ w.extendsHeap t := by
  cases a with
  | text _ => exact ⟨_,_,.text,World.unchanged _⟩
  | record _ _ _ => exact ⟨_,_,.recordValue ok,World.push_preserves _ _ _⟩
  | instanceValue p =>
    obtain ⟨i,t,run,pres⟩ := constructed r w (input := p) ok
    exact ⟨_,_,.instanceValue run,pres⟩

def singleton (r : Realm) (v : V) : Object :=
  Arrays.build (some r.arrayProto) 1 [some v]

inductive Prepared (strict : Bool) (r : Realm) (w : World S) :
    Option Argument → List V → World S → Prop where
  | call : Prepared strict r w none [] w
  | apply : Evaluated r w a v t →
      Arrays.literal (some r.arrayProto) [some v] = some (singleton r v) →
      t.heap.node t.heap.nodes.length = none →
      TemporalBuiltin.Bound strict "args" t.heap.nodes.length →
      Prepared strict r w (some a) [v] (t.push (singleton r v) none)

def Loaded (w : World S) (a : Option Argument) (args : List V) : Prop :=
  match a with
  | none => args = []
  | some _ => ∃ i v, args = [v] ∧ Reads w.heap i Assign.lengthKey (num 1) ∧
      Reads w.heap i (Assign.indexKey 0) v

def Remains (w : World S) (a : Option Argument) (args : List V) : Prop :=
  ∀ u, w.extendsHeap u → Loaded u a args

theorem prepared (strict : Bool) (r : Realm) (w : World S) {a : Option Argument}
    (ok : safe a = true) :
    ∃ args t, Prepared strict r w a args t ∧ w.extendsHeap t ∧ Remains t a args := by
  cases a with
  | none => exact ⟨[],w,.call,World.unchanged _,fun _ _ => rfl⟩
  | some a =>
    obtain ⟨v,t,run,pres⟩ := evaluated r w (a := a) ok
    let o := singleton r v
    obtain ⟨fresh,node,_,kept⟩ := World.push_state t o none
    refine ⟨_,_,.apply run rfl fresh (TemporalBuiltin.bound _ _ _),World.append pres kept,?_⟩
    intro u future
    have hit := (future.2 _ _ node).1
    have length : o.own Assign.lengthKey = some (.data (num 1) true false false) := rfl
    have zero : o.own (Assign.indexKey 0) = some (.fresh v) :=
      Arrays.build_slot _ _ (xs := [some v]) (by change 1 ≤ Arrays.maxLength; decide) (i := 0) (by decide)
    exact ⟨_,_,rfl,IntrinsicOwn.reads hit length,IntrinsicOwn.reads hit zero⟩

end JsProof.Test262.TemporalBrand
