import FlowInput

namespace UserProof
open JsProof.Flow
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

abbrev m := FlowInput.program
def result (x : Int) := (120 : Int).tdiv x
def quotient := bigint "quotient" (· ≠ 0) result

def divisor : Decl := ⟨"quotient",["x"],false,[.ret (.binary .div (.lit (big 120)) (.ident "x"))]⟩
def method := Expr.call (.get (.ident "quotient") (key "bind"))
  [.lit (.primitive .null),.ident "x"]
def maker : Decl := ⟨"defer",["x"],true,[.ret method]⟩
def delayed := Expr.call (.ident "defer") [.ident "x"]
def caller : Decl := ⟨"viaBound",["x"],true,[.ret (.call delayed [])]⟩

def Built (h t : Heap) (x : Int) :=
  Binding.Made m h t 1 divisor (.primitive .null) [big x]

/-- Creation is valid even at zero. The heap now contains an executable
bound function, with its original target and a copy of the argument. -/
def factory : Contract where
  name := "defer"
  pre := fun h _ args => Extension m h ∧ ∃ x, args = [big x]
  post := fun h _ args out t => out = .ok (.object h.nodes.length) ∧
    ∀ x, args = [big x] → Built h t x

def direct : Contract where
  name := "viaBound"
  pre := fun h _ args => Extension m h ∧ ∃ x, args = [big x] ∧ x ≠ 0
  post := fun h _ args out t => ∀ x, args = [big x] → Built h t x ∧ out = .ok (big (result x))

def contracts := [quotient,factory,direct]
abbrev sys := guarded m contracts
def start (h : Heap) (r : Val) (x : Int) : World := ⟨h,[Env.params ["x"] [big x]],r⟩

theorem division : Satisfies m contracts divisor quotient := by
  refine ⟨rfl,bigint_live (z := 1) (by decide),?_⟩
  apply bigint_body
  intro h r x nz
  let s := start h r x
  refine ⟨_,s,Runs.returned ?_,rfl,rfl⟩
  exact Runs.binary (x := big 120) (y := big x) (u := s)
    .done rfl (.localValue rfl) (div_big _ _ nz)

theorem creates {h : Heap} (before : Extension m h) (r : Val) (x : Int) :
    ∃ t, Runs sys (eval m method) (start h r x) (.ok (.object h.nodes.length))
      (start t r x) ∧ Built h t x := by
  let s := start h r x
  have hit : Module.functionAt m 1 = some divisor := rfl
  obtain ⟨t,created,made⟩ := Binding.createStatic (s := s) before hit (by decide)
    (by decide) (.primitive .null) [big x] contracts
  have f : Runs sys (eval m (.ident "quotient")) s (.ok (.object 1)) s := .localValue rfl
  refine ⟨t,?_,made⟩
  exact Runs.callValue (f.memberRef _) (Binding.staticLookup hit s sys).2.2
    (.argumentsCons .done (.argumentsCons (.localValue rfl) .done)) created

theorem deferred : Satisfies m contracts maker factory := by
  refine ⟨rfl,Contract.witness (args := [big 0]) ?_ ⟨Extension.initial _,0,rfl⟩,?_⟩
  · intro v mem; cases List.mem_singleton.mp mem; trivial
  rintro h r _ ⟨before,x,rfl⟩
  obtain ⟨t,ran,ok⟩ := creates before r x
  refine ⟨_,_,Runs.returned ran,rfl,?_⟩
  intro y same
  cases same
  exact ok

theorem delayedCall {h : Heap} (before : Extension m h) (r : Val) (x : Int) :
    ∃ t, Runs sys (evaluate m delayed) (start h r x) (.ok (.value (.object h.nodes.length)))
      (start t r x) ∧ Built h t x := by
  let s := start h r x
  have makerOk : CallableMeets m contracts 2 factory := deferred.callable rfl rfl
  obtain ⟨o,u,ran,⟨eq,made⟩,frames,self⟩ := makerOk s .undef [big x] ⟨before,x,rfl⟩
  have same : u = start u.heap r x := by cases u; cases frames; cases self; rfl
  rw [same,eq] at ran
  refine ⟨u.heap,?_,made x rfl⟩
  have name : Runs sys (evaluate m (.ident "defer")) s (.ok (.ref (.localVar "defer"))) s := .done
  exact Runs.callOperand name (.localValue rfl) (.argumentsCons (.localValue rfl) .done) ran

theorem invoke {h t : Heap} {x : Int} (made : Built h t x) (nz : x ≠ 0)
    (frames : List Frame) (self supplied : Val) :
    let u : World := ⟨t,frames,self⟩
    Runs sys (.send (.invoke h.nodes.length supplied [])) u (.ok (big (result x))) u := by
  have target : CallableMeets m contracts 1 quotient := division.callable rfl rfl
  have chain : Binding.Chain m t h.nodes.length supplied [] 1 (.primitive .null) [big x] :=
    .link made.ready .stop
  obtain ⟨o,u,ran,post,fr,recv⟩ := chain.forward target ⟨x,rfl,nz⟩ frames self
  obtain ⟨heap,answer⟩ := bigint_result (x := x) (domain := (· ≠ 0)) (name := "quotient") (f := result) nz post
  have same : u = ⟨t,frames,self⟩ := by cases u; cases heap; cases fr; cases recv; rfl
  rw [same,answer] at ran
  exact ran

theorem via : Satisfies m contracts caller direct := by
  refine ⟨rfl,Contract.witness (args := [big 1]) ?_ ⟨Extension.initial _,1,rfl,by decide⟩,?_⟩
  · intro v mem; cases List.mem_singleton.mp mem; trivial
  rintro h r _ ⟨before,x,rfl,nz⟩
  obtain ⟨t,ran,made⟩ := delayedCall before r x
  let s := start t r x
  have called := invoke made nz s.frames r .undef
  refine ⟨_,s,Runs.returned (Runs.callValue ran .done .done called),?_⟩
  intro y same
  cases same
  exact ⟨made,rfl⟩

theorem checked : Verified m contracts :=
  ⟨(by intro bad; cases bad),(by decide +kernel),
    .cons division (.cons deferred (.cons via .nil))⟩

/-- The very same creation expression succeeds at zero. No guarded call
can pass that captured zero to the divisor, even with a new receiver. -/
theorem zero_refused {h : Heap} (before : Extension m h) (r : Val) :
    ∃ t, Runs sys (evaluate m delayed) (start h r 0) (.ok (.value (.object h.nodes.length)))
        (start t r 0) ∧
      ∀ frames self supplied args o u, ¬ Runs sys
        (.send (.invoke h.nodes.length supplied args)) ⟨t,frames,self⟩ o u := by
  obtain ⟨t,created,made⟩ := delayedCall before r 0
  refine ⟨t,created,?_⟩
  intro frames self supplied args o u ran
  have chain : Binding.Chain m t h.nodes.length supplied args 1 (.primitive .null) (big 0::args) :=
    .link made.ready .stop
  obtain ⟨x,same,nz⟩ := chain.required (fn := divisor) (c := quotient) rfl rfl rfl ran
  cases same
  exact nz rfl

end UserProof
