import FlowInput

open JsProof.Flow JsProof.Flow.Mapping
open JsProof.Objects.Assign (lengthKey indexKey)
namespace UserProof
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

abbrev m := FlowInput.program
def result (x : Int) := (120 : Int).tdiv x
abbrev nonzero (x : Int) := x ≠ 0

def quotient := bigint "quotient" nonzero result
def viaCall := bigint "viaCall" nonzero result

/-- Length and index 0 may be inherited. No array brand is required. -/
structure One (h : Heap) (i : Nat) (x : Int) : Prop where
  plain : Module.callableIn m h i = none
  regular : ∀ k, Proxy.barrier h i k = none
  length : Data h i lengthKey (num 1)
  value : Data h i (indexKey 0) (big x)

def viaList (name : String) : Contract where
  name := name
  pre := fun h _ args => ∃ i x, args = [.object i] ∧ One h i x ∧ nonzero x
  post := fun h _ args out t => h = t ∧ ∀ i x, args = [.object i] → One h i x →
    out = .ok (big (result x))

def contracts := [quotient,viaCall,viaList "viaApply",viaList "viaReflect"]
abbrev sys := guarded m contracts

def divisor : Decl := ⟨"quotient",["x"],false,[.ret (.binary .div (.lit (big 120)) (.ident "x"))]⟩
def direct : Decl := ⟨"viaCall",["x"],true,
  [.ret (.call (.get (.ident "quotient") (key "call")) [.lit (.primitive .null),.ident "x"])]⟩
def method := Expr.call (.get (.ident "quotient") (key "apply"))
  [.lit (.primitive .null),.ident "xs"]
def reflect := Expr.reflectApply [.ident "quotient",.lit (.primitive .null),.ident "xs"]
def wrapper (name : String) (expr : Expr) : Decl := ⟨name,["xs"],true,[.ret expr]⟩

theorem division : Satisfies m contracts divisor quotient := by
  refine ⟨rfl,bigint_live (z := 1) (by decide),?_⟩
  apply bigint_body
  intro h r x nz
  let s : World := ⟨h,[Env.params ["x"] [big x]],r⟩
  refine ⟨_,s,Runs.returned ?_,rfl,rfl⟩
  exact Runs.binary (x := big 120) (y := big x) (u := s)
    .done rfl (.localValue rfl) (div_big _ _ nz)

theorem sat : CallableMeets m contracts 1 quotient := division.callable rfl rfl

theorem unchanged (s : World) (x : Int) (nz : nonzero x) {code : Action Val}
    (ok : wp sys code (quotient.ensures s (.primitive .null) [big x]) s) :
    Runs sys code s (.ok (big (result x))) s := by
  obtain ⟨out,t,ran,post,frames,self⟩ := ok
  obtain ⟨heap,answer⟩ := bigint_result nz post
  have same : t = s := by cases s; cases t; cases heap; cases frames; cases self; rfl
  rw [same,answer] at ran
  exact ran

theorem callChecked : Satisfies m contracts direct viaCall := by
  refine ⟨rfl,bigint_live (z := 1) (by decide),?_⟩
  apply bigint_body
  intro h r x nz
  let s : World := ⟨h,[Env.params ["x"] [big x]],r⟩
  have called := unchanged s x nz (sat.callMethod rfl ⟨x,rfl,nz⟩)
  refine ⟨_,s,Runs.returned ?_,rfl,rfl⟩
  have base : Runs sys (eval m (.ident "quotient")) s (.ok (.object 1)) s := .localValue rfl
  have read := (Forward.static_read (m := m) (id := 1) (fn := ⟨some divisor.functionName,1⟩)
    rfl s sys).1
  exact Runs.callValue (base.memberRef _) read
    (.argumentsCons .done (.argumentsCons (.localValue rfl) .done)) called

theorem one_arg {s : World} {i : Nat} {x : Int} (one : One s.heap i x) :
    Runs sys (Forward.collect (Forward.active m) (.apply (.object i)))
      s (.ok [big x]) s := by
  have measured : Runs sys (Forward.size (Forward.reads m) i) s
      (.ok (JsProof.Objects.ArraySearch.truncate (.ofNat 1))) s :=
    (one.length.read one.plain (one.regular _)).thenDo .done
  exact measured.thenDo ((one.value.read one.plain (one.regular _)).thenDo .done)

def start (h : Heap) (r : Val) (i : Nat) : World := ⟨h,[Env.params ["xs"] [.object i]],r⟩

def Computes (e : Expr) : Prop :=
  ∀ h r i x, One h i x → nonzero x →
    Runs sys (eval m e) (start h r i) (.ok (big (result x))) (start h r i)

theorem applied : Computes method := by
  intro h r i x one nz
  let s := start h r i
  have got := one_arg (s := Forward.context s 1) one
  have called := unchanged s x nz (sat.applyMethod rfl got ⟨x,rfl,nz⟩)
  have base : Runs sys (eval m (.ident "quotient")) s (.ok (.object 1)) s := .localValue rfl
  have read := (Forward.static_read (m := m) (id := 1) (fn := ⟨some divisor.functionName,1⟩)
    rfl s sys).2
  exact Runs.callValue (base.memberRef _) read
    (.argumentsCons .done (.argumentsCons (.localValue rfl) .done)) called

theorem reflected : Computes reflect := by
  intro h r i x one nz
  let s := start h r i
  have got := one_arg (s := s) one
  have called := unchanged s x nz (sat s _ [big x] ⟨x,rfl,nz⟩)
  have forwarded := (Forward.target_iff (id := 1) (arg := .primitive .null) rfl got).mpr called
  have args : Runs sys (arguments m [.ident "quotient",.lit (.primitive .null),.ident "xs"]) s
      (.ok [.object 1,.primitive .null,.object i]) s :=
    .argumentsCons (.localValue rfl) (.argumentsCons .done (.argumentsCons (.localValue rfl) .done))
  apply Runs.value
  rw [reflect,evaluate]
  apply Runs.rvalue
  rw [reflectApply,Runs.read_iff]
  exact args.thenDo forwarded

theorem accepted {x : Int} (nz : nonzero x) (name : String) :
    let h := InputArray.heap m [some (big x)]
    let args : List Val := [.object (InputArray.address m)]
    admissible m h .undef args ∧ (viaList name).pre h .undef args := by
  have small : [some (big x)].length ≤ JsProof.Objects.Arrays.maxLength := by
    change 1 ≤ JsProof.Objects.Arrays.maxLength
    decide
  have src := InputArray.source m small
  refine ⟨⟨.inr (InputArray.valid small ?_),trivial,?_⟩,
    _,x,rfl,⟨src.ordinary,src.regular,src.length,src.slots 0 (Nat.zero_lt_succ 0)⟩,nz⟩
  · intro v mem
    cases List.mem_singleton.mp mem
    trivial
  · intro v mem
    cases List.mem_singleton.mp mem
    exact ⟨_,InputArray.allocated m _⟩

theorem listChecked {e : Expr} (name : String) (proof : Computes e) :
    Satisfies m contracts (wrapper name e) (viaList name) := by
  refine ⟨rfl,⟨_,_,_,accepted (x := 1) (by decide) name⟩,?_⟩
  rintro h r _ ⟨i,x,rfl,one,nz⟩
  let s := start h r i
  refine ⟨_,s,Runs.returned (proof h r i x one nz),rfl,?_⟩
  intro j y same second
  cases same
  have eq := ((one_arg (s := s) one).deterministic (one_arg (s := s) second)).1
  change Except.ok [big x] = (Except.ok [big y] : Exit (List Val)) at eq
  cases eq
  rfl

theorem checked : Verified m contracts :=
  ⟨(by intro bad; cases bad),(by decide +kernel),
    .cons division (.cons callChecked (.cons (listChecked "viaApply" applied)
      (.cons (listChecked "viaReflect" reflected) .nil)))⟩

/-- Even an indirect apply cannot invoke quotient on zero in a guarded run. -/
theorem zero_refused {s t : World} {i : Nat} {out : Reply} (zero : One s.heap i 0) :
    ¬ Runs sys (.send (.invoke (Forward.applyId m) (.object 1)
      [.primitive .null,.object i])) s out t := by
  intro ran
  have bad := Forward.apply_required (fn := divisor) (c := quotient) rfl rfl rfl
    (one_arg (s := Forward.context s 1) zero) ran
  obtain ⟨x,same,nz⟩ := bad
  cases same
  exact nz rfl

end UserProof
