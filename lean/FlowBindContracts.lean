import FlowForwardContracts
import FlowCallable

/-! Compositional rules for bound calls. A bound wrapper has no
declaration contract of its own. Every invocation of its eventual
declared target still requires the original precondition on the
actual receiver, arguments and current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

structure Binding.Present (m : Module) (h : Heap) (i : Nat) (b : BoundFunction) : Prop where
  fresh : Module.callableAt m i = none
  free : closureAt h i = none
  hit : boundAt h i = some b

variable {m : Module} {cs : Contracts} {s t : World} {out : Reply} {h : Heap}
  {b : BoundFunction} {i j : Nat} {r a : Val} {xs ys : List Val} {c : Contract}

namespace Binding

def bindId (m : Module) := Module.builtin m (Module.methodTable.length + 2)

theorem inherited {fn : Callable} (regular : Proxy.exotic s.heap i = false) (root : Act.compact s.heap i = true)
    (hit : Module.callableIn m s.heap i = some fn)
    (missing : (s.heap.node i).bind (·.own (key "bind")) = none) (sys : Machine) :
    Runs sys (Act.readAt m i (key "bind")) s (.ok (.object (bindId m))) s := by
  have x : Act.hiddenFunctionKey s.heap i (key "bind") = true := by
    rw [Act.hiddenFunctionKey.eq_def,missing]; rfl
  rw [Act.readAt,Runs.read_iff,Proxy.simple_read (Act.compact_path regular root _),hit,x]
  dsimp only
  cases (Module.callableAt m i).isNone && fn.functionName.isSome <;>
    first | exact .done | rw [Act.readExtra,Act.extraProperty,root]; exact .done

theorem registered (h : Heap) (i : Nat) (b : BoundFunction) :
    boundAt (register i b h) i = some b := by
  change Slots.findBound i ((_,_) :: _) = _
  rw [Slots.findBound,ite_eq_left rfl]

theorem retained (h : Heap) (b : BoundFunction) (different : j ≠ i) :
    boundAt (register i b h) j = boundAt h j := by
  change Slots.findBound j ((_,_) :: _) = _
  rw [Slots.findBound,ite_eq_right different]
  rfl

theorem Present.install (fresh : Module.callableAt m i = none)
    (free : closureAt h i = none) (b : BoundFunction) :
    Present m (register i b h) i b := ⟨fresh,free,registered _ _ _⟩

theorem Present.enabled (hit : Present m h i b) : Forward.enabled m h i = true := by
  rw [Forward.enabled,Module.callableIn,hit.fresh,hit.free,hit.hit]
  rfl

theorem Present.visible (hit : Present m h i b) : Module.opaqueFunction m h i = false := by
  rw [Module.opaqueFunction,Module.callableIn,hit.fresh,hit.free,hit.hit]
  rfl

/-- A finite sequence of bound wrappers. Calling a wrapper itself
never changes the heap before its target is invoked. -/
inductive Chain (m : Module) (h : Heap) : Nat → Val → List Val → Nat → Val → List Val → Prop where
  | stop {i : Nat} {r : Val} {xs : List Val} : Chain m h i r xs i r xs
  | link {b : BoundFunction} {i j : Nat} {r a : Val} {xs ys : List Val} :
      Present m h i b → Chain m h b.target b.receiver (b.args ++ xs) j a ys →
      Chain m h i r xs j a ys

end Binding

theorem Runs.bound_iff {allow : Permission} (hit : Binding.Present m s.heap i b) :
    Runs (system m allow) (.send (.invoke i r xs)) s out t ↔
      allow (.invoke i r xs) s ∧ ∃ u,
      Runs (system m allow) (.send (.invoke b.target b.receiver (b.args ++ xs)))
        ⟨s.heap,[[]],r⟩ out u ∧ t = {s with heap := u.heap} := by
  obtain ⟨f,n⟩ := Module.dynamic hit.fresh
  rw [Runs.send_iff]
  apply and_congr_right
  intro _
  change Runs _ (expand m (.invoke i r xs)) _ _ _ ↔ _
  rw [expand,f,n]
  dsimp only
  rw [Runs.read_iff,hit.free,hit.hit]
  dsimp only
  rw [Act.enter,Runs.read_iff,Runs.write_iff,Runs.bind_iff]
  constructor
  · rintro ⟨v,w,ran,rest⟩
    obtain ⟨rfl,eq⟩ := Runs.done_iff.mp (Runs.write_iff.mp (Runs.read_iff.mp rest))
    exact ⟨w,ran,eq.symm⟩
  · rintro ⟨w,ran,rfl⟩
    exact ⟨_,_,ran,.read (.write .done)⟩

theorem Runs.guarded_bound (hit : Binding.Present m s.heap i b) :
    Runs (guarded m cs) (.send (.invoke i r xs)) s out t ↔
      ∃ u, Runs (guarded m cs) (.send (.invoke b.target b.receiver (b.args ++ xs)))
        ⟨s.heap,[[]],r⟩ out u ∧ t = {s with heap := u.heap} := by
  rw [guarded,Runs.bound_iff hit,permit,(Module.dynamic hit.fresh).1]
  exact and_iff_right trivial

theorem Binding.Chain.forward (chain : Chain m h i r xs j a ys)
    (sat : CallableMeets m cs j c) (pre : c.pre h a ys) (frames : List Frame) (self : Val) :
    wp (guarded m cs) (.send (.invoke i r xs)) (c.ensures ⟨h,frames,self⟩ a ys)
      ⟨h,frames,self⟩ := by
  induction chain generalizing frames self with
  | stop => exact sat _ _ _ pre
  | link hit _ ih =>
    obtain ⟨o,u,ran,post,_⟩ := ih sat pre [[]] _
    exact ⟨o,_,(Runs.guarded_bound hit).mpr ⟨_,ran,rfl⟩,post,rfl,rfl⟩

theorem Binding.Chain.required {fn : Decl} (chain : Chain m h i r xs j a ys)
    (found : Module.functionAt m j = some fn) (listed : contractAt cs j = some c)
    (named : c.name = fn.name) {frames : List Frame} {self : Val}
    (ran : Runs (guarded m cs) (.send (.invoke i r xs)) ⟨h,frames,self⟩ out t) :
    c.pre h a ys := by
  induction chain generalizing frames self t with
  | stop => exact (permit_iff found listed named).mp (Runs.send_iff.mp ran).1
  | link hit _ ih =>
    obtain ⟨_,inside,_⟩ := (Runs.guarded_bound hit).mp ran
    exact ih found listed inside

def BoundFunction.contract (b : BoundFunction) (m : Module) (i : Nat) (c : Contract) : Contract where
  name := "bound " ++ c.name
  pre := fun h _ args => Binding.Present m h i b ∧ c.pre h b.receiver (b.args ++ args)
  post := fun h _ args => c.post h b.receiver (b.args ++ args)

theorem CallableMeets.bound (sat : CallableMeets m cs b.target c) (i : Nat) :
    CallableMeets m cs i (b.contract m i c) := by
  rintro s r args ⟨hit,pre⟩
  obtain ⟨o,u,ran,post,_⟩ := sat ⟨s.heap,[[]],r⟩ b.receiver (b.args ++ args) pre
  exact ⟨o,_,(Runs.guarded_bound hit).mpr ⟨_,ran,rfl⟩,post,rfl,rfl⟩

end JsProof.Flow
