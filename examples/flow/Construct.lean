import FlowInput

namespace UserProof
open JsProof.Flow
open JsProof.Flow.Construction
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

abbrev m := FlowInput.program
def field := key "value"
def param := Expr.ident "value"
def write := Stmt.expr (.assign (.get .self field) param)
def stmt := Stmt.branch .newTarget write (.ret param)
def box : Decl := ⟨"Box",["value"],false,[stmt]⟩
def buildBox := Expr.construct (.ident "Box") [param]
def unbox : Decl := ⟨"unpack",["value"],true,[.ret (.get buildBox field)]⟩
def proto := Module.prototypeBase m

/-- A plain call returns the argument and leaves the heap unchanged. -/
def ordinary := single "Box" (fun x : Val => x) (fun _ => True) Except.ok

/-- Every extension preserves the initial module registry. The result
retains the exact fresh instance, including its link to Box.prototype. -/
def result : Contract where
  name := "unpack"
  pre := fun h _ args => Extension m h ∧ ∃ x, args = [x] ∧ validValue h x
  post := fun h _ args out t => ∀ x, args = [x] →
    out = .ok x ∧ t = installed h proto field x

def contracts := [ordinary,result]
abbrev sys := guarded m contracts

def caller (h : Heap) (r x : Val) : World := ⟨h,[Env.params ["value"] [x]],r⟩

theorem plain : Satisfies m contracts box ordinary := by
  refine ⟨rfl,single_live (x := .undef) trivial trivial,?_⟩
  apply single_body (fun _ _ eq => eq)
  intro h r x _
  let s := caller h r x
  have cond : Runs sys (eval m .newTarget) s (.ok .undef) s :=
    target_iff.mpr ⟨_,rfl,rfl,rfl⟩
  have get : Runs sys (eval m param) s (.ok x) s := .localValue rfl
  have back : Runs sys (exec m (.ret param)) s (.error (.ret x)) s := by
    rw [exec]
    exact get.thenDo .done
  have branch : Runs sys (exec m stmt) s (.error (.ret x)) s := Runs.branch cond back
  exact ⟨_,_,branch.earlyReturn,rfl,rfl⟩

/-- The constructor must prove its own behavior. It sees a fresh
receiver after prototype selection, and an object as new.target. -/
def spec : Spec where
  pre := fun h fresh _ args => ∃ base x, Extension m base ∧ h = instanceHeap base proto ∧
    fresh = base.nodes.length ∧ args = [x]
  post := fun h fresh _ args out t => ∀ x, args = [x] →
    out = .ok (.object fresh) ∧ t = updateOwn h fresh (shell proto) field (.fresh x)

theorem initializes : Meets m contracts 1 spec := by
  apply Meets.static (fn := box) (c := ordinary) rfl rfl rfl
  rintro _ _ nt _ ⟨h,x,before,rfl,rfl,rfl⟩
  let id := h.nodes.length
  let s := start (instanceHeap h proto) id nt box.params [x] []
  let t := {s with heap := installed h proto field x}
  have ptr : h.node proto = some (Closure.prototype 1) := before.fixed rfl
  have cond : Runs sys (eval m .newTarget) s (.ok (.object nt)) s :=
    target_iff.mpr ⟨_,rfl,rfl,rfl⟩
  have get : Runs sys (eval m param) s (.ok x) s := .localValue rfl
  have put : Runs sys (Act.writeAt m id field x) s (.ok x) t :=
    initialize_field before ptr (by decide +kernel) rfl rfl (by decide +kernel) x _ _
  have wrote : Runs sys (exec m write) s (.ok ()) t :=
    (Runs.assignMember (Runs.thisValue m rfl) get put).discard
  have branch : Runs sys (exec m stmt) s (.ok ()) t := Runs.branch cond wrote
  have all : Runs sys (execList m box.body) s (.ok ()) t := branch.sequence .done
  have success : Runs sys (Act.finishCall (execList m box.body)) s (.ok .undef) t :=
    all.bind .done
  refine ⟨⟨x,rfl,trivial⟩,_,_,success,?_⟩
  intro y eq
  cases eq
  exact ⟨rfl,(extend_last h (shell proto) _).symm⟩

theorem construct {h : Heap} (before : Extension m h) (r x : Val) :
    Runs sys (eval m buildBox) (caller h r x) (.ok (.object h.nodes.length))
      (caller (installed h proto field x) r x) := by
  let s := caller h r x
  let w := freshWorld s proto
  let path : Route := ⟨1,1,[],false⟩
  have found : Module.functionAt m 1 = some box := rfl
  have target : Runs sys (eval m (.ident "Box")) s (.ok (.object 1)) s := .localValue rfl
  have read : Runs sys (Act.readAt m 1 (key "prototype")) s (.ok (.object proto)) s :=
    prototype found (before.fixed (o := Module.functionObject proto) rfl) rfl
  have allowed : Ready m s proto :=
    ready before rfl (before.fixed (o := Closure.prototype 1) rfl)
  have pre : spec.pre w.heap h.nodes.length path.newTarget (path.prefixArgs ++ [x]) :=
    ⟨h,x,before,rfl,rfl,rfl⟩
  obtain ⟨o,t,ran,post,frames,recv⟩ := Meets.apply (s := w) (r := path)
    (args := [x]) (fresh := h.nodes.length) initializes pre
  obtain ⟨same,stored⟩ := post x rfl
  have exactHeap : t.heap = installed h proto field x :=
    stored.trans (extend_last h (shell proto) _)
  have after : t = caller (installed h proto field x) r x := by
    cases t
    dsimp only at frames recv exactHeap
    cases frames
    cases recv
    cases exactHeap
    rfl
  rw [same,after] at ran
  have args : Runs sys (arguments m [param]) s (.ok [x]) s :=
    .argumentsCons (.localValue rfl) .done
  exact Runs.construct target args (instantiate (r := path) (declared found) rfl read allowed ran)

theorem unpacked : Satisfies m contracts unbox result := by
  refine ⟨rfl,Contract.witness (args := [.undef]) ?_ ⟨Extension.initial _,.undef,rfl,trivial⟩,?_⟩
  · intro x mem; cases List.mem_singleton.mp mem; trivial
  rintro h r _ ⟨before,x,rfl,_⟩
  have get : Runs sys (eval m (.get buildBox field)) (caller h r x) (.ok x)
      (caller (installed h proto field x) r x) :=
    Runs.member (construct before r x) (Own.read (initialized before proto field x))
  refine ⟨_,_,get.returned,?_⟩
  intro y same
  cases same
  exact ⟨rfl,rfl⟩

theorem checked : Verified m contracts :=
  ⟨(by intro bad; cases bad),(by decide +kernel),.cons plain (.cons unpacked .nil)⟩

end UserProof
