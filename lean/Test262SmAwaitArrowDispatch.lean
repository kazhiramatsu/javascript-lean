import Test262SmAwaitArrowRead
import Test262SmCompileOrder

/-!
Separate constructor arguments, conversions, accepted and rejected syntax, direct and indirect eval, and the one persistent f binding. Dynamic string permission and pristine built-in constructor prototypes are supplied by the authenticated host.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmAwaitArrow
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open SmAwaitParams (Flavor Goal Code Legal Store)

open JsProof.Objects.DynamicFunction (Source Prepared prepare_iff)
open SmCompile (argument convert)

def args (e : Expr) (p : Bool) : List V :=
  if p then [.primitive (.text (ascii "x = " ++ e.text false)),.primitive (.text [])]
  else [.primitive (.text (e.text false))]

def source (e : Expr) (p : Bool) : Source :=
  if p then ⟨ascii "x = " ++ e.text false,[]⟩ else ⟨[],e.text false⟩

theorem prepared (e p h) : Prepared argument convert h (args e p) (.ok (source e p),h) := by
  cases p
  · exact prepare_iff.mp rfl
  · have h' : Prepared argument convert h (args e true)
        (.ok ⟨(ascii "x = " ++ e.text false) ++ [],[]⟩,h) := prepare_iff.mp rfl
    rw [List.append_nil] at h'
    exact h'

def anonymous : Object := {properties := GeneratorMeta.metadata "anonymous" 0}

/-- Projecting away prototypes and code slots, successful constructors each
create a new anonymous function. The default parameter does not add to length. -/
def create (c : Code) (s : Store) : Store :=
  if c.valid then ⟨(s.heap.allocate anonymous).2,s.global⟩
  else ⟨SmCaught.next s.heap,s.global⟩

def Request.normal (x : Request) (a : Bool) := !(a || x.both)

inductive Created (x : Request) (a p : Bool) (s : Store) : Prop
  | success (expected : x.normal a = true) (ok : Legal false false (wrapper x.inner a p).goal)
      (fresh : s.heap.node s.heap.nodes.length = none)
      (function : (create (wrapper x.inner a p) s).heap.node s.heap.nodes.length =
        some anonymous) : Created x a p s
  | failed (expected : x.normal a = false) (bad : ¬Legal false false (wrapper x.inner a p).goal)
      (caught : SmCaught.Checked s.heap (create (wrapper x.inner a p) s).heap) : Created x a p s

theorem created_iff {s : Store} (ready : s.Ready) (x a p) :
    Created x a p s ↔ (wrapper x.inner a p).valid = x.normal a := by
  constructor
  · intro ok
    cases ok with
    | success eq yes => exact (SmAwaitParams.valid_iff.mpr yes).trans eq.symm
    | failed eq bad => exact (SmAwaitParams.invalid_iff.mpr bad).trans eq.symm
  · intro eq
    cases expected : x.normal a with
    | true =>
      have good := eq.trans expected
      exact .success expected (SmAwaitParams.valid_iff.mp good) (s.heap.allocate_fresh anonymous)
        (by rw [create,ite_eq_left good];exact s.heap.node_allocate anonymous)
    | false =>
      have bad := eq.trans expected
      exact .failed expected (SmAwaitParams.invalid_iff.mp bad)
        (by rw [create,ite_eq_right (Bool.eq_false_iff.mp bad)];exact SmCaught.Ready.caught ready)

/-- The only generated Script in this specialized evaluator is the template
instantiated with exactly this closed arrow expression. -/
def decoder (e : Expr) (a p : Bool) (s : Text) : Option Code :=
  if s = scriptText e a p then some (wrapper e a p) else none

theorem decoder_iff {e a p s c} :
    decoder e a p s = some c ↔ s = scriptText e a p ∧ c = wrapper e a p := by
  unfold decoder
  split
  · rename_i eq
    exact ⟨fun h => ⟨eq,(Option.some.inj h).symm⟩, fun h => congrArg some h.2.symm⟩
  · rename_i ne
    exact ⟨(fun h => by cases h),fun h => False.elim (ne h.1)⟩

def request (x : Request) (a p : Bool) : SmAwaitParams.Input :=
  ⟨scriptText x.inner a p,wrapper x.inner a p,x.normal a⟩

theorem decodes (x a p) :
    decoder x.inner a p (request x a p).source = some (request x a p).code :=
  decoder_iff.mpr ⟨rfl,rfl⟩

def Job.site (j : Job) (strict : Bool) : EvalResult.Site :=
  ⟨strict,decide (j.method = .direct)⟩

def Job.advance (j : Job) (x : Request) (a strict : Bool) (s : Store) :=
  let c := wrapper x.inner a j.parameter
  if j.method = .dynamic then create c s else s.advance (j.site strict) c

def Job.Tried (j : Job) (x : Request) (a strict : Bool) (s : Store) :=
  if j.method = .dynamic then
    Prepared argument convert s.heap (args x.inner j.parameter) (.ok (source x.inner j.parameter),s.heap) ∧
    Created x a j.parameter s
  else SmAwaitParams.Checked (decoder x.inner a j.parameter)
    (request x a j.parameter) (j.site strict) s

theorem tried_iff {s : Store} (ready : s.Ready) (j : Job) (x a strict) :
    j.Tried x a strict s ↔ (!(a || x.inner.forces)) = x.normal a := by
  rw [←valid x.inner a j.parameter, Job.Tried]
  split
  · rw [created_iff ready]
    exact ⟨And.right,fun ok => ⟨prepared _ _ _,ok⟩⟩
  · exact SmAwaitParams.checked_iff ready (decodes x a j.parameter) _

theorem Job.after {s : Store} (ready : s.Ready) (j : Job) (x a strict) :
    (j.advance x a strict s).Ready := by
  unfold Job.advance
  dsimp only
  split
  · unfold create;split
    · exact Heap.allocate_preserves ready anonymous
    · exact SmCaught.Ready.after ready
  · exact ready.after _ _

theorem Job.size (j : Job) (x a strict s) :
    (j.advance x a strict s).heap.nodes.length = s.heap.nodes.length+1 := by
  unfold Job.advance
  dsimp only
  split
  · unfold create;split <;> simp only [Heap.allocate,SmCaught.next,List.length_append,
      List.length_cons,List.length_nil]
  · exact Store.size _ _ _

theorem Job.global (j : Job) (x a strict s) :
    (j.advance x a strict s).global =
    (if j.method = .indirect ∧ (!(a || x.inner.forces)) = true then some s.heap.nodes.length
      else s.global) := by
  cases j with
  | mk method p =>
    cases method with
    | dynamic =>
      change (create _ _).global = s.global
      unfold create;split <;> rfl
    | direct => exact Store.direct _ _ _
    | indirect =>
      change (s.advance ⟨strict,false⟩ (wrapper x.inner a p)).global = _
      rw [Store.advance,valid]
      cases h : !(a || x.inner.forces) <;> rfl

end JsProof.Test262.SmAwaitArrow
