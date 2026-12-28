import Test262RegExpShieldCall

/-! Global callback initialization occurs after the template calls.
Preservation is required at each assertion. The inherited accessors
therefore remain armed for the whole sequence. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShield
open Objects
open StringScripts (World)
open RegExpIterator (globalId)

def execute (ns : Names) (cb : Option Closure) : List Request → World → Option World
  | [],h => some h
  | q :: qs,h => (step ns cb q h).bind (execute ns cb qs)

inductive Executed (ns : Names) (cb : Option Closure) : List Request → World → World → Prop
  | nil : Executed ns cb [] h h
  | cons : Step ns cb q h u → Executed ns cb qs u t → Executed ns cb (q::qs) h t

theorem executed (ok : execute ns cb qs h = some t) : Executed ns cb qs h t := by
  induction qs generalizing h with
  | nil => cases ok;exact .nil
  | cons q qs ih =>
    rw [execute] at ok
    obtain ⟨u,first,more⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih more)

theorem Poisoned.stays {t : World} (old : Poisoned h i) (eq : t.node 1 = h.node 1) : Poisoned t i := by
  obtain ⟨o,g,s,node,slot,calls⟩ := old
  exact ⟨o,g,s,eq.trans node,slot,calls⟩

theorem Executed.keeps (ok : Executed ns cb qs h t) (old : Poisoned h i) : Poisoned t i := by
  induction ok with
  | nil => exact old
  | cons first _ ih => exact ih (old.stays first.unchanged)

def assign (name : String) (h : World) : Option World :=
  write (h.allocate fn).2 name (.object h.nodes.length)

structure Assigned (name : String) (h t : World) : Prop where
  fresh : h.node h.nodes.length = none
  slot : (h.allocate fn).2.node h.nodes.length = some fn
  bound : Written (h.allocate fn).2 name (.object h.nodes.length) t

theorem assigned (ok : assign name h = some t) : Assigned name h t :=
  ⟨h.allocate_fresh fn,h.node_allocate fn,written ok⟩

theorem Assigned.keeps (ok : Assigned name h t) (old : Poisoned h i) : Poisoned t i := by
  obtain ⟨o,g,s,node,slot,calls⟩ := old
  obtain ⟨_,_,_,_,eq⟩ := ok.bound false
  refine ⟨o,g,s,?_,slot,calls⟩
  rw [eq,Heap.node_setNode_other _ (show 1 ≠ globalId by decide)]
  exact Heap.allocate_preserves node _

structure Program where
  pre : Prefix
  front : List Request
  replacement : Values.Text
  last : List Request
  deriving Lean.ToExpr

def finish (p : Program) : Option World := do
  let h ← setup p.pre
  let t ← execute p.pre.names none p.front h
  let u ← assign p.pre.names.replacer t
  execute p.pre.names (some ⟨t.nodes.length,p.replacement⟩) p.last u

def check (p : Program) := (finish p).isSome

def Verified (p : Program) :=
  ∃ h t u v, Prepared p.pre h ∧ Executed p.pre.names none p.front h t ∧
    Assigned p.pre.names.replacer t u ∧
    Executed p.pre.names (some ⟨t.nodes.length,p.replacement⟩) p.last u v ∧
    ∀ j, j < p.pre.count → Poisoned h j ∧ Poisoned t j ∧ Poisoned u j ∧ Poisoned v j

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : finish p with
  | none => rw [hit] at ok;cases ok
  | some v =>
    unfold finish at hit
    obtain ⟨h,start,next⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨t,front,rest⟩ := Assign.bind_some_iff.mp next
    obtain ⟨u,funBound,last⟩ := Assign.bind_some_iff.mp rest
    have a := prepared start
    have b := executed front
    have c := assigned funBound
    have d := executed last
    refine ⟨h,t,u,v,a,b,c,d,?_⟩
    intro j less
    have first := a.protectedRange j less
    have second := b.keeps first
    have third := c.keeps second
    exact ⟨first,second,third,d.keeps third⟩

end JsProof.Test262.RegExpShield
