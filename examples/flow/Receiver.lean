import FlowInput

namespace UserProof
open JsProof.Flow
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

abbrev m := FlowInput.program
def body : List Stmt := [.ret .self]
def label : JsProof.Values.Text := [112,105,99,107]

/-- A later call may use any receiver and any argument list. Only the
chosen function identity has to remain bound to the same executable. -/
def receives (i : Nat) (fn : Closure) (result : Val → Val) : Contract where
  name := "pick"
  pre := fun h _ _ => closureAt h i = some fn
  post := fun h r _ out t => out = .ok (result r) ∧ t = h

def available (h : Heap) (i : Nat) (result : Val → Val) : Prop :=
  ∃ fn, closureAt h i = some fn ∧
    ∀ cs, CallableMeets m cs i (receives i fn result)

theorem ready {h i fn result}
    (fresh : Module.callableAt m i = none)
    (saved : closureAt h i = some fn) (code : fn.body = body)
    (scripted : fn.scripted = true) (direct : ∀ args, Env.thisSlot (Env.params fn.params args :: fn.frames) = none)
    (select : ∀ v, fn.effective v = result v) : available h i result := by
  refine ⟨fn,saved,?_⟩
  intro cs s r args now
  exact ⟨_,s,Runs.returnThis r args fresh (fn := fn) now code scripted (direct args),
    ⟨congrArg Except.ok (select r),rfl⟩,rfl,rfl⟩

def lexical : Contract where
  name := "captureThis"
  pre := fun h _ _ => Module.arrayProto m < h.nodes.length
  post := fun h r _ out t =>
    out = .ok (.object h.nodes.length) ∧ available t h.nodes.length (fun _ => r)

def ordinary : Contract where
  name := "makeFunction"
  pre := fun h _ _ => Module.arrayProto m < h.nodes.length
  post := fun h _ _ out t =>
    let i := h.nodes.length
    out = .ok (.object i) ∧ available t i id ∧
      t.node i = some (Closure.constructor [] (some label) (i+1)) ∧
      t.node (i+1) = some (Closure.prototype i)

def literal : Contract where
  name := "makeObject"
  pre := fun h _ _ => Extension m h
  post := fun h _ _ out t =>
    let i := h.nodes.length
    let j := i+1
    out = .ok (.object i) ∧ available t j id ∧
      (∀ sys (s : World), s.heap = t →
        Runs sys (Act.readAt m i (key "pick")) s (.ok (.object j)) s) ∧
      t.node j = some (Closure.surface [] (some label))

def contracts := [lexical,ordinary,literal]

def arrow : Decl := ⟨"captureThis",[],true,[.ret (.arrow [] body (some []))]⟩
def ordinaryFn : Decl := ⟨"makeFunction",[],true,
  [.ret (.function (some "pick") [] body (some label))]⟩
def objectFn : Decl := ⟨"makeObject",[],true,
  [.ret (.record [(some (.lit (keyValue (key "pick"))),.method .plain [] body)])]⟩

theorem capture_ok : Satisfies m contracts arrow lexical := by
  refine ⟨rfl,Contract.witness (args := []) (by intro _ mem; cases mem)
    (Extension.initial m).after_intrinsics,?_⟩
  intro h receiver args large
  let s : World := ⟨h,[[]],receiver⟩
  refine ⟨_,_,Runs.returned (Runs.arrow (s := s) m [] body (some [])),rfl,?_⟩
  exact ready (Module.past_builtins (Nat.le_of_lt large)) (Closure.saved s [] body (some []))
    rfl rfl (fun _ => rfl) (fun _ => rfl)

theorem function_ok : Satisfies m contracts ordinaryFn ordinary := by
  refine ⟨rfl,Contract.witness (args := []) (by intro _ mem; cases mem)
    (Extension.initial m).after_intrinsics,?_⟩
  intro h receiver args large
  let s : World := ⟨h,[[]],receiver⟩
  refine ⟨_,_,Runs.returned (Runs.function (s := s) m (some "pick") [] body (some label)),
    rfl,?_,Closure.ordinary_node _ _ _ _ _,Closure.prototype_node _ _ _ _ _⟩
  exact ready (Module.past_builtins (Nat.le_of_lt large))
    (Closure.ordinary_saved s (some "pick") [] body (some label)) rfl rfl (fun _ => rfl) (fun _ => rfl)

theorem object_ok : Satisfies m contracts objectFn literal := by
  refine ⟨rfl,Contract.witness (args := []) (by intro _ mem; cases mem) (Extension.initial m),?_⟩
  intro h receiver args before
  let i := h.nodes.length
  let s : World := ⟨h,[[]],receiver⟩
  let mid := extend s blank
  let j := mid.heap.nodes.length
  let k := key "pick"
  let t := Method.install mid i blank k .plain [] body
  have node : mid.heap.node i = some blank := h.node_allocate blank
  have size : j = i+1 := List.length_append
  have step : Runs (guarded m contracts) (eval m
      (.record [(some (.lit (keyValue k)),.method .plain [] body)])) s (.ok (.object i)) t :=
    Runs.literal (Method.field node k .plain [] body .done)
  refine ⟨_,_,Runs.returned step,rfl,?_⟩
  change available t.heap (i+1) id ∧
    (∀ sys (s : World), s.heap = t.heap → Runs sys (Act.readAt m i k) s (.ok (.object (i+1))) s) ∧
    t.heap.node (i+1) = some (Closure.surface [] (some label))
  rw [← size]
  refine ⟨?_,?_,Method.shape node k .plain [] body⟩
  · have after : Module.arrayProto m ≤ j := by
      rw [size]; exact Nat.le_succ_of_le (Nat.le_of_lt before.after_intrinsics)
    exact ready (Module.past_builtins after) (Method.executable mid i blank k .plain [] body)
      rfl rfl (fun _ => rfl) (fun _ => rfl)
  · intro sys now same
    have hidden : closureAt t.heap i = none := by
      have ne : i ≠ j := by rw [size]; exact Nat.ne_of_lt (Nat.lt_succ_self _)
      have prev : closureAt mid.heap i = none := by
        change closureAt h i = none
        rw [closureAt,before.lexical.1]; rfl
      exact (Closure.registered_other mid _ (mid.heap.allocate (Closure.surface [] (some label))).2 ne).trans prev
    have ordinary : Module.callableIn m t.heap i = none := by
      rw [Module.callableIn,Module.past_builtins (Nat.le_of_lt before.after_intrinsics),hidden]
      change (boundAt h i).map (fun b => (⟨some b.label,0⟩ : Callable)) = none
      rw [boundAt,before.lexical.2.2]
      rfl
    have own : Own m now.heap i (Method.placed blank k .plain j) k (.fresh (.object j)) := by
      rw [same]
      exact ⟨ordinary,Method.home node k .plain [] body,JsProof.Objects.Object.own_put _ _ _,
        before.untagged,before.regular _⟩
    exact own.read

theorem checked : Verified m contracts :=
  ⟨(by intro h; cases h),(by decide +kernel),
    .cons capture_ok (.cons function_ok (.cons object_ok .nil))⟩

end UserProof
