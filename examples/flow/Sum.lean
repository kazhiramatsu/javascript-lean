import FlowInput

namespace UserProof
open JsProof.Flow
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

abbrev m := FlowInput.program

def total : Nat → Int
  | 0 => 0
  | n+1 => (n+1 : Nat) + total n

theorem twice (n : Nat) : 2 * total n = (n : Int) * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,Int.natCast_succ,Int.mul_add,ih,← Int.add_mul,Int.add_comm 2,Int.mul_comm]
    exact congrArg ((n : Int) + 1 |>.mul) (Int.add_assoc (n : Int) 1 1).symm

def arg := Expr.ident "n"
def test := Expr.binary .eq arg (.lit (big 0))
def dec := Expr.binary .sub arg (.lit (big 1))
def recurse := Expr.call (.ident "sum") [dec]
def body : List Stmt := [.ret (.choose test (.lit (big 0)) (.binary .add arg recurse))]
def label := some [115,117,109]
def captured (j : Nat) (r : Val) : Closure :=
  ⟨["n"],body,label,r,[[⟨"sum",.shared j,false⟩]],.lexical⟩

structure Ready (h : Heap) (id j : Nat) (r : Val) : Prop where
  fresh : Module.callableAt m id = none
  saved : closureAt h id = some (captured j r)
  self : Module.entryAt h.extra.cells j = some (some (.object id))

def sum (id j : Nat) (thisValue : Val) : Contract where
  name := "sum"
  pre := fun h _ args => Ready h id j thisValue ∧ ∃ n : Nat, args = [big n]
  post := fun h _ args out t => t = h ∧ ∀ n : Nat, args = [big n] →
    out = .ok (big (total n)) ∧ 2 * total n = (n : Int) * (n+1)

/-- Each recursive invocation uses the location that was reserved before
the function was allocated. The recursive edge strictly lowers n. -/
theorem induction_call {id j r} (cs : Contracts) (n : Nat) (s : World) (receiver : Val)
    (ready : Ready s.heap id j r) :
    Runs (guarded m cs) (.send (.invoke id receiver [big n])) s (.ok (big (total n))) s := by
  induction n generalizing s receiver with
  | zero =>
    apply (Runs.guarded_closure ready.fresh ready.saved).mpr
    refine ⟨(captured j r).start [big 0] s.heap,?_,rfl⟩
    exact .read .done
  | succ n ih =>
    let inner := (captured j r).start [big (n+1 : Nat)] s.heap
    have x : Runs (guarded m cs) (eval m arg) inner (.ok (big (n+1 : Nat))) inner :=
      .localValue rfl
    have testFalse : Runs (guarded m cs) (eval m test) inner (.ok (flag false)) inner :=
      Runs.binary (y := big 0) x rfl .done rfl
    have sub : Runs (guarded m cs) (eval m dec) inner (.ok (big n)) inner := by
      refine Runs.binary (y := big 1) x rfl .done ?_
      change some (Except.ok (ε := Abrupt) (big (((n+1 : Nat) : Int) - 1))) = _
      rw [Int.natCast_succ,Int.add_sub_cancel]
    have lookup : Module.lookup m inner "sum" = some (.object id) :=
      Module.lookup_iff.mpr ready.self
    have call : Runs (guarded m cs) (eval m recurse) inner (.ok (big (total n))) inner :=
      Runs.namedCall lookup (Runs.argumentsCons sub .done) (ih inner .undef ready)
    apply (Runs.guarded_closure ready.fresh ready.saved).mpr
    refine ⟨inner,Runs.returned (Runs.choose testFalse ?_),rfl⟩
    exact Runs.binary x rfl call rfl

theorem available (cs : Contracts) (id j r) : CallableMeets m cs id (sum id j r) := by
  rintro s receiver _ ⟨ok,n,rfl⟩
  refine ⟨_,s,induction_call cs n s receiver ok,⟨rfl,?_⟩,rfl,rfl⟩
  intro k same
  have eq : n = k := by
    have h : (n : Int) = (k : Int) := by cases (List.cons.inj same).1; rfl
    exact Int.ofNat_inj.mp h
  cases eq
  exact ⟨rfl,twice _⟩

def makeSum : Contract where
  name := "makeSum"
  pre := fun h _ _ => Module.arrayProto m < h.nodes.length
  post := fun h r _ out t =>
    let id := h.nodes.length
    let j := h.extra.cells.length
    out = .ok (.object id) ∧ Ready t id j r ∧ ∀ cs, CallableMeets m cs id (sum id j r)

def sumTo : Contract where
  name := "sumTo"
  pre := fun h _ args => Module.arrayProto m < h.nodes.length ∧ ∃ n : Nat, args = [big n]
  post := fun h _ args out t => Ready t h.nodes.length h.extra.cells.length .undef ∧
    ∀ n : Nat, args = [big n] → out = .ok (big (total n)) ∧
      2 * total n = (n : Int) * (n+1)

def contracts := [makeSum,sumTo]
def factory : Decl := ⟨"makeSum",[],true,[
  .reserve false "sum",.initLexical "sum" (.arrow ["n"] body label),.ret (.ident "sum")]⟩
def applySum : Decl := ⟨"sumTo",["n"],true,[
  .declare false "f" (.call (.ident "makeSum") []),.ret (.call (.ident "f") [arg])]⟩

theorem factory_ok : Satisfies m contracts factory makeSum := by
  refine ⟨rfl,?_,?_⟩
  · exact Contract.witness (args := []) (by intro v mem; cases mem) (Extension.initial m).after_intrinsics
  intro h r args large
  let s : World := ⟨h,[[]],r⟩
  let id := h.nodes.length
  let j := h.extra.cells.length
  let before := Env.reserve s [] [] false "sum"
  let allocated := Closure.allocate before ["n"] body label
  let after := {allocated with heap := Env.replaceCell allocated.heap j (.object id)}
  have early : Module.entryAt allocated.heap.extra.cells j = some none := Env.newest _ _
  have self : Module.entryAt after.heap.extra.cells j = some (some (.object id)) :=
    Env.replaced (Env.entryBound early) _
  have save : Ready after.heap id j r := ⟨Module.past_builtins (Nat.le_of_lt large),
    Closure.saved before ["n"] body label,self⟩
  have found : Module.lookup m after "sum" = some (.object id) :=
    Module.lookup_iff.mpr self
  have store : Runs (guarded m contracts)
      (exec m (.initLexical "sum" (.arrow ["n"] body label))) before (.ok ()) after :=
    Runs.initLexical (frame := [⟨"sum",.shared j,false⟩]) (fs := [])
      (x := "sum") (w := false) (Runs.arrow m _ _ _) rfl rfl early
  refine ⟨_,after,?_,rfl,save,fun cs => available cs _ _ _⟩
  exact Runs.starting (Runs.reserve (s := s) false "sum" rfl)
    (store.starting (Runs.returned (.localValue found)))

theorem client_ok : Satisfies m contracts applySum sumTo := by
  refine ⟨rfl,?_,?_⟩
  · apply Contract.witness (args := [big 0])
    · intro v mem
      cases List.mem_singleton.mp mem
      exact trivial
    · exact ⟨(Extension.initial m).after_intrinsics,0,rfl⟩
  rintro h r _ ⟨large,n,rfl⟩
  let s : World := ⟨h,[Env.params ["n"] [big n]],r⟩
  let id := h.nodes.length
  obtain ⟨_,t,create,⟨rfl,ready,proof⟩,frames,_⟩ :=
    factory_ok.invoke (s := s) (id := 1) (r := .undef) (args := []) rfl rfl large
  have init : Runs (guarded m contracts) (eval m (.call (.ident "makeSum") [])) s
      (.ok (.object id)) t := Runs.namedCall (i := 1) rfl .done create
  let u := {t with frames := [[⟨"f",.direct (.object id),false⟩,⟨"n",big n,true⟩]]}
  have step : Runs (guarded m contracts)
      (exec m (.declare false "f" (.call (.ident "makeSum") []))) s (.ok ()) u := by
    rw [exec]
    apply init.thenDo
    rw [Act.declare,Runs.read_iff,frames]
    exact .write .done
  obtain ⟨out,z,call,⟨heap,post⟩,_⟩ :=
    proof contracts u .undef [big n] ⟨ready,n,rfl⟩
  obtain ⟨rfl,_⟩ := post n rfl
  refine ⟨_,z,step.starting (Runs.returned ?_),?_,post⟩
  · exact Runs.namedCall (i := id) (u := u) rfl
      (Runs.argumentsCons (u := u) (.localValue rfl) .done) call
  · rw [heap]; exact ready

theorem checked : Verified m contracts :=
  ⟨(by intro h; cases h),(by decide +kernel),.cons factory_ok (.cons client_ok .nil)⟩

end UserProof
