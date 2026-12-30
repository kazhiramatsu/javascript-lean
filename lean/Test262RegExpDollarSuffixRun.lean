import Test262RegExpDollarSuffixInvoke

/-! A single binding is reused. On each row the next RegExpExec
must read this row's own assignment, with the previous heap intact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
namespace JsProof.Test262.RegExpDollarSuffix
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text Frame library)
open RegExpSubstitution (budget)
open RegExpReplace (parameters argument functional Material unboxed)

def step (h : World) (r : Row) : Option World := do
  let (out,t) ← invoke r h
  guard (decide (out = r.expected))
  return t

theorem stepped (ok : step h r = some t) : Invoked r h r.expected t := by
  obtain ⟨⟨out,u⟩,hit,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,seen,done⟩ := Assign.bind_some_iff.mp tail
  rw [of_decide_eq_true (GeneratorMeta.guarded seen)] at hit
  cases done
  exact invoked hit

def execute : World → List Row → Option World
  | h,[] => some h
  | h,r::rs => do execute (← step h r) rs

inductive Ran (name : String) : World → List Row → World → Prop where
  | done : Ran name h [] h
  | next : (∀ strict, RegExpLexicalMatch.Local strict (localEnv name) name (.object rx)) →
      Invoked r h r.expected u → Ran name u rs t → Ran name h (r::rs) t

theorem ran (name : String) (ok : execute h rs = some t) : Ran name h rs t := by
  induction rs generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    rw [execute] at ok
    obtain ⟨u,first,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (fun strict => (binding name strict).2.read) (stepped first) (ih tail)

def check (p : Program) := !p.steps.isEmpty && (execute initial p.steps).isSome

def Verified (p : Program) :=
  (∀ strict, base.declare (.script strict) (key p.name) .mutable = some (uninitialized p.name) ∧
    RegExpLexicalMatch.Initialized strict (uninitialized p.name) p.name (.object rx) (localEnv p.name)) ∧
  RegExpTemplate.globalRef.Read start.heap ∧
  factory.strings.isRegExp start.heap .undef = some (.normal false,start.heap) ∧
  RegExpInstantiate.Instantiated factory runtime start .undef .undef (.returned rx,slots) ∧
  slots.slots rx = some ⟨frame.source,frame.flags,frame.pattern⟩ ∧
  (!p.steps.isEmpty) = true ∧ ∃ t, Ran p.name initial p.steps t

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨rows,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨seen,primitive,allocated,filled,_⟩ := constructor
  refine ⟨binding p.name,seen,primitive,allocated,filled,rows,?_⟩
  cases done : execute initial p.steps with
  | none => rw [done] at accepted;cases accepted
  | some t => exact ⟨t,ran _ done⟩

end JsProof.Test262.RegExpDollarSuffix
