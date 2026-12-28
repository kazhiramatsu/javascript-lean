import Test262IntlGetterData

/-!
The published var is an ordinary own global property. A const binding
leaves the global object alone. After the descriptor allocation and
initialization all reads and the destructive probe use the resulting
heap. A guard which fails performs no probe.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlGetter
open Objects
open GeneratorMeta (ascii str key num V)
open IntrinsicOwn (HasSlot Reads Fresh Part getOwnDescriptor)

def Constant (strict : Bool) (global : Object) (binding : Key) (value : V) : Prop :=
  ∃ (before after : TopLevel.Env),
    (TopLevel.Env.mk global []).declare (.script strict) binding .constant = some before ∧
    before.read (.script strict) binding = none ∧
    before.initialize binding value = some after ∧
    after.read (.script strict) binding = some value ∧
    after.target = global ∧ ∀ v, after.assign (.script strict) binding v = none

theorem constant (strict : Bool) (global : Object) (binding : Key) (value : V) :
    Constant strict global binding value := by
  let clean := TopLevel.Env.mk global []
  let first := clean.push binding ⟨none,false⟩
  refine ⟨first,first.push binding ⟨some value,false⟩,rfl,TopLevel.read_head ..,
    TopLevel.initialize_head ..,TopLevel.read_head ..,rfl,?_⟩
  exact fun _ => TopLevel.immutable ..

variable {S : Type}
def Bind (strict : Bool) (global : Object) (t u : Heap S) (gl j g : ObjectId) : Form → Prop
  | .variable => IntrinsicOwn.Published t u gl (key "desc") (.object j) ∧
      Reads u gl (key "desc") (.object j)
  | .getter => t = u ∧ Constant strict global (key "getter") (.object g)
  | .ifGetter => t = u ∧ Constant strict global (key "propdesc") (.object j) ∧
      Constant strict global (key "getter") (.object g)
  | .descriptor | .ifDescriptor => t = u ∧ Constant strict global (key "propdesc") (.object j)

structure Initial (p : Program) (global : Object) (h : Heap S) (gl i g : ObjectId) : Prop where
  live : h.node gl = some global
  getter : ∃ o, h.node g = some o
  separate : i ≠ g
  holder : HasSlot h i p.attr (field g)
  needed : Required h g p.property p.test
  declared : p.form = .variable → HasSlot h gl (key "desc") (IntrinsicOwn.slot .undef)
  distinct : i ≠ gl ∧ g ≠ gl

def Frame (t u : Heap S) (gl : ObjectId) : Prop :=
  ∀ {i o}, i ≠ gl → t.node i = some o → u.node i = some o

theorem Frame.slot {t u : Heap S} {gl i : ObjectId} {k d} (f : Frame t u gl)
    (ne : i ≠ gl) (x : HasSlot t i k d) : HasSlot u i k d := by
  obtain ⟨o,n,a⟩ := x
  exact ⟨o,f ne n,a⟩

theorem Frame.required {h t u : Heap S} {gl g j proto : ObjectId} {q d a}
    (f : Frame t u gl) (allocated : Fresh h t proto j d) (ne : g ≠ gl)
    (req : Required h g q a) : Required u g q a := by
  cases a with
  | accessor => trivial
  | metadata => exact f.slot ne (IntrinsicOwn.HasSlot.after_alloc req allocated)

theorem bind (strict : Bool) (global : Object) {p : Program} {h t : Heap S}
    {gl i g j proto : ObjectId} (init : Initial p global h gl i g)
    (fresh : Fresh h t proto j (field g)) :
    ∃ u, Bind strict global t u gl j g p.form ∧ Frame t u gl := by
  cases eq : p.form with
  | «variable» =>
    obtain ⟨u,write⟩ := IntrinsicOwn.publish ((init.declared eq).after_alloc fresh) (.object j)
    exact ⟨u,⟨write,IntrinsicOwn.HasSlot.read write.ready⟩,write.frame⟩
  | ifGetter => exact ⟨t,⟨rfl,constant ..,constant ..⟩,fun _ x => x⟩
  | _ => exact ⟨t,⟨rfl,constant ..⟩,fun _ x => x⟩

def Executed (strict : Bool) (p : Program) (global : Object) (calls : IntrinsicType.Callability)
    (h : Heap S) (gl i g proto : ObjectId) : Prop :=
  ∃ j t u, getOwnDescriptor h i proto p.attr = some (.normal (.object j),t) ∧
    Fresh h t proto j (field g) ∧ j ≠ i ∧
    Bind strict global t u gl j g p.form ∧ p.form.enters (.object j) = true ∧
    Reads u j Part.getter.key (.object g) ∧
    IntrinsicType.typeOf calls (.object g) = str "function" ∧
    Tested u i j g p.property p.test

theorem execute {p : Program} (ok : p.test.Correct p.property) (strict : Bool)
    (global : Object) {calls : IntrinsicType.Callability} {h : Heap S} {gl i g : ObjectId}
    (proto : ObjectId) (init : Initial p global h gl i g) (fn : calls g = true) :
    Executed strict p global calls h gl i g proto := by
  obtain ⟨o,node,hit⟩ := init.holder
  obtain ⟨j,t,run,alloc⟩ := IntrinsicOwn.returned node hit proto
  obtain ⟨u,bound,frame⟩ := bind strict global init alloc
  have result := frame (alloc.distinct init.live) alloc.result
  have proj (k : Part) (v : V) (eq : IntrinsicOwn.contents (field g) k = some v) :
      Reads u j k.key v := by
    refine IntrinsicOwn.reads (w := true) (e := true) (c := true) result ?_
    rw [IntrinsicOwn.materialized,eq]; rfl
  exact ⟨j,t,u,run,alloc,alloc.distinct node,bound,enters _ _,
    proj .getter _ rfl,by simp only [IntrinsicType.typeOf,fn,ite_true],
    tested (p := p) ok (frame.slot init.distinct.1 (init.holder.after_alloc alloc))
      (proj .setter _ rfl) (frame.required alloc init.distinct.2 init.needed)⟩

end JsProof.Test262.IntlGetter
