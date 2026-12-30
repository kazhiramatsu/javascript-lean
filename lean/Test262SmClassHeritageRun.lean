import Test262SmClassHeritageCall
import ObjectEffects

/-!
Reset the written slots on each iteration. Measure both prototype edges, construct twice with the active new.target and call the inherited instance, overriding instance and inherited static method. The final two attempted classes reuse the mutated ordinary function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassHeritage
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmClassPrototype (Loop loop loop_iff)

def clear (r : Flags) (h : Store) : Option Store := do
  let u ← assign h global "baseMethodCalled" (flag r.method)
  let w ← assign u global "staticMethodCalled" (flag r.staticMethod)
  assign w global "overrideCalled" (.primitive (.text r.overrideValue))

def Cleared (r : Flags) (h t : Store) :=
  ∃ u w, SmSuperOnce.Write (key "baseMethodCalled") (flag r.method) h global u ∧
    SmSuperOnce.Write (key "staticMethodCalled") (flag r.staticMethod) u global w ∧
    SmSuperOnce.Write (key "overrideCalled") (.primitive (.text r.overrideValue)) w global t

theorem clear_iff {r h t} : clear r h = some t ↔ Cleared r h t := by
  constructor
  · intro ok
    obtain ⟨_,a,tail⟩ := unpack ok
    obtain ⟨_,b,c⟩ := unpack tail
    exact ⟨_,_,assign_iff.mp a,assign_iff.mp b,assign_iff.mp c⟩
  · rintro ⟨_,_,a,b,c⟩
    exact repack (assign_iff.mpr a) (repack (assign_iff.mpr b) (assign_iff.mpr c))

def inherited (p : Program) : Request :=
  ⟨"method","baseMethodCalled",flag p.expected.method⟩
def overrideTest (p : Program) : Request :=
  ⟨"override","overrideCalled",.primitive (.text p.expected.overrideValue)⟩
def staticTest (p : Program) : Request :=
  ⟨"staticMethod","staticMethodCalled",flag p.expected.staticMethod⟩

def body (p : Program) (cs : List Closure) (b : Nat) (h : Store) (f : Nat) : Option Store := do
  let u ← clear p.reset h
  let m ← measure p.heritage b u f
  let n ← inspect cs b f (b-1) (inherited p) m
  let o ← inspect cs b f (f-1) (overrideTest p) n
  call cs o f b (staticTest p)

def Round (p : Program) (cs : List Closure) (b : Nat) (h : Store) (f : Nat) (t : Store) :=
  ∃ u n o, Cleared p.reset h u ∧ Measured p.heritage b u f u ∧
    Inspected cs b f (b-1) (inherited p) u n ∧ Inspected cs b f (f-1) (overrideTest p) n o ∧
    Called cs o f b (staticTest p) t

theorem round_iff {p cs b h f t} : body p cs b h f = some t ↔ Round p cs b h f t := by
  constructor
  · intro ok
    obtain ⟨_,reset,a⟩ := unpack ok
    obtain ⟨_,read,b⟩ := unpack a
    have whereAt := measure_iff.mp read
    cases whereAt.same
    obtain ⟨_,first,c⟩ := unpack b
    obtain ⟨_,second,third⟩ := unpack c
    exact ⟨_,_,_,clear_iff.mp reset,whereAt,inspect_iff.mp first,inspect_iff.mp second,
      call_iff.mp third⟩
  · rintro ⟨_,_,_,reset,read,first,second,third⟩
    exact repack (clear_iff.mpr reset) (repack (measure_iff.mpr read)
      (repack (inspect_iff.mpr first) (repack (inspect_iff.mpr second) (call_iff.mpr third))))

theorem Constructed.size {b f h i t} (made : Constructed b f h i t) :
    i = h.nodes.length ∧ t.nodes.length = i+1 := by
  obtain ⟨_,_,alloc,_⟩ := made.receiver.2
  cases alloc
  exact ⟨rfl,by simp only [List.length_append,List.length_cons,List.length_nil]⟩

theorem Called.size {cs h i o r t} (ok : Called cs h i o r t) :
    t.nodes.length = h.nodes.length := by
  obtain ⟨_,_,_,_,_,_,_,_,write⟩ := ok.selected
  rcases Objects.Set.effects write with no | ⟨_,⟨_,_,_,_,_,_,commit⟩,done⟩ |
      ⟨_,_,_,_,_,_,err⟩
  · cases no
  · cases done
    rw [commit]
    exact List.length_set ..
  · cases err

theorem Round.receivers {p cs b h f t} (ok : Round p cs b h f t) :
    ∃ u a i v d j w, Cleared p.reset h u ∧
      Constructed b f u i a ∧ u.node i = none ∧
      Called cs a i (b-1) (inherited p) v ∧
      Constructed b f v j d ∧ v.node j = none ∧ i < j ∧
      Called cs d j (f-1) (overrideTest p) w ∧
      Called cs w f b (staticTest p) t := by
  obtain ⟨u,v,w,reset,_,⟨i,a,c1,q⟩,⟨j,d,c2,r⟩,s⟩ := ok
  obtain ⟨_,_,_,fresh⟩ := c1.receiver.2
  obtain ⟨_,_,_,next⟩ := c2.receiver.2
  exact ⟨u,a,i,v,d,j,w,reset,c1,fresh,q,c2,next,
    by rw [c2.size.1,q.size,c1.size.2];exact Nat.lt_succ_self _,r,s⟩

def begin (h : Store) : State := ⟨TargetSuper.fresh TargetSuper.origin "base" 0 h,[]⟩

def run (p : Program) : Option Store := do
  let w ← nullCases p
  let b := w.heap.nodes.length + 1
  let a ← populate w.heap.nodes.length (begin w.heap) (methods p)
  let d ← makeChild b a "derived" p.derived
  let e ← makeChild b d "derivedExpr" p.derivedExpr
  let z ← loop (body p e.closures b) e.heap [a.heap.nodes.length+1,d.heap.nodes.length+1]
  poison p.invalidPrototype z.heap

def Executed (p : Program) (t : Store) :=
  ∃ (w : SmClassPrototype.World) (a d e : State) (z : SmClassPrototype.World),
    let b := w.heap.nodes.length + 1
    NullCases p w ∧ Populated w.heap.nodes.length (begin w.heap) (methods p) a ∧
    Child b a "derived" p.derived d ∧ Child b d "derivedExpr" p.derivedExpr e ∧
    Loop (Round p e.closures b) e.heap [a.heap.nodes.length+1,d.heap.nodes.length+1] z ∧
    ClassDefinition.Selected (gate false) z.heap (.primitive (.text p.string1)) (.typeError,z.heap) ∧
    ClassDefinition.Selected (gate false) z.heap (.primitive (.text p.string2)) (.typeError,z.heap) ∧
    Poisoned p.invalidPrototype z.heap t

theorem run_iff {p t} : run p = some t ↔ Executed p t := by
  constructor
  · intro ok
    obtain ⟨_,initial,x⟩ := unpack ok
    obtain ⟨_,methods,y⟩ := unpack x
    obtain ⟨_,decl,s⟩ := unpack y
    obtain ⟨_,expr,r⟩ := unpack s
    obtain ⟨_,loop,last⟩ := unpack r
    exact ⟨_,_,_,_,_,nullCases_iff.mp initial,populate_iff.mp methods,child_iff.mp decl,
      child_iff.mp expr,(loop_iff round_iff).mp loop,primitive _ _,primitive _ _,poison_iff.mp last⟩
  · rintro ⟨_,_,_,_,_,initial,methods,decl,expr,loop,_,_,last⟩
    exact repack (nullCases_iff.mpr initial) (repack (populate_iff.mpr methods)
      (repack (child_iff.mpr decl) (repack (child_iff.mpr expr)
        (repack ((loop_iff round_iff).mpr loop) (poison_iff.mpr last)))))

theorem Child.fresh {b a name value d} (decl : Child b a name value d) :
    a.heap.nodes.length+1 < d.heap.nodes.length := by
  obtain ⟨_,h,_,ctor,_,_,⟨_,defined⟩,_⟩ := decl.links
  have distinct : a.heap.nodes.length+1 ≠ (entry (replacement value)).home a.heap.nodes.length :=
    Nat.succ_ne_self _
  have same := defined.frame.2 _ distinct
  apply Heap.node_lt
  rw [same]
  exact Heap.allocate_preserves ctor _

theorem Executed.both {p t} (ok : Executed p t) :
    ∃ b cs u f v g r s,
      TargetSuper.extendsFrom u b (b-1) ∧ f < g ∧
      Round p cs b v f r ∧ (∃ h, Round p cs b h g s) ∧
      ClassDefinition.Selected (gate true) t (.object nope) (.typeError,t) := by
  obtain ⟨w,a,d,e,z,_,_,decl,_,⟨_,_,_,_,_,visits⟩,_,_,poisoned⟩ := ok
  cases visits with
  | more _ _ _ round rest =>
    cases rest with
    | more _ _ _ later _ =>
      exact ⟨_,_,_,_,_,_,_,_,decl.links.1,Nat.lt_trans decl.fresh (Nat.lt_succ_self _),round,⟨_,later⟩,
        poisoned.reject.2⟩

end JsProof.Test262.SmClassHeritage
