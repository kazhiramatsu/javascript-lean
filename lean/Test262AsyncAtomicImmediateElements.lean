import Test262AtomicImmediate
import Test262AsyncPromise

/-!
Array elements execute left to right in one agent. A store returns the
converted scalar, and the subsequent wait compares the committed cell.
Only immediate native responses project to primitive array elements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicImmediate
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

inductive Item where
  | store (argument : Scalar)
  | wait (query : Query)
  deriving Lean.ToExpr, Repr

structure Observation where
  record : Record
  value : Datum
  result : Option Response

def stored (f : Format) (x : Int) : Datum :=
  if f.big then .big x else .number (.ofInt x)

theorem boxed (f : Format) (x : Int) :
    f.box x = Objects.Value.primitive (stored f x) := by
  rw [Format.box,stored]
  cases f.big <;> rfl

def write (l : Layout) (w : Nat) (x : Scalar) (n : Int) : Observation :=
  ⟨⟨⟨.write true x,.discard⟩,w,⟨.write,n,residue (fmt l).width n⟩⟩,stored (fmt l) n,none⟩

def receive (l : Layout) (w : Nat) (r : Response) : Observation :=
  ⟨inspected l w,.text r.answer.string,some r⟩

def evaluate (env : Environment) (w : Nat) : Item → Option Observation
  | .store x => do
    guard (admitted env.layout)
    let n ← AtomicCell.integer (fmt env.layout) x
    pure (write env.layout w x n)
  | .wait q => do
    let r ← respond env w q
    pure (receive env.layout w r)

inductive Evaluated (env : Environment) (w : Nat) : Item → Observation → Prop where
  | store : admitted env.layout = true → AtomicCell.integer (fmt env.layout) x = some n →
      Evaluated env w (.store x) (write env.layout w x n)
  | wait : Responds env w q r → Evaluated env w (.wait q) (receive env.layout w r)

theorem evaluate_iff : evaluate env w item = some o ↔ Evaluated env w item o := by
  constructor
  · intro ok
    cases item with
    | store x =>
      rw [evaluate] at ok
      cases valid : admitted env.layout <;> rw [valid] at ok
      · cases ok
      obtain ⟨_,_,rest⟩ := unpack ok
      obtain ⟨n,conv,e⟩ := unpack rest
      cases e
      exact .store valid conv
    | wait q =>
      obtain ⟨r,res,e⟩ := unpack ok
      cases e
      exact .wait (respond_iff.mp res)
  · intro ok
    cases ok with
    | store valid conv => rw [evaluate,valid,conv]; rfl
    | wait got => rw [evaluate,respond_iff.mpr got]; rfl

theorem Evaluated.valid (ok : Evaluated env w item o) :
    admitted env.layout = true ∧ o.record.prior = w ∧
    o.record.Checked (fmt env.layout) ∧ o.record.call.step.atomic = true ∧
    (fmt env.layout).box o.record.reply.result =
      (match item with
       | .store _ => .primitive o.value
       | .wait _ => (fmt env.layout).box ((fmt env.layout).interpret w)) := by
  cases ok with
  | store a x => exact ⟨a,rfl,⟨.write x,rfl⟩,rfl,boxed _ _⟩
  | wait got => exact ⟨got.valid,rfl,⟨.read,rfl⟩,rfl,rfl⟩

theorem Evaluated.response (ok : Evaluated env w (.wait q) o) :
    ∃ r, o.result = some r ∧ Responds env w q r ∧ o.value = .text r.answer.string ∧
      o.record.reply.word = w := by
  cases ok with
  | wait got => exact ⟨_,rfl,got,rfl,rfl⟩

structure Sample where
  events : List Observation
  last : Nat

def gather (env : Environment) (w : Nat) : List Item → Option Sample
  | [] => some ⟨[],w⟩
  | item :: rest => do
    let observed ← evaluate env w item
    let tail ← gather env observed.record.reply.word rest
    pure ⟨observed::tail.events,tail.last⟩

inductive Gathered (env : Environment) : Nat → List Item → Sample → Prop where
  | nil : Gathered env w [] ⟨[],w⟩
  | cons : Evaluated env w x o → Gathered env o.record.reply.word xs tail →
      Gathered env w (x::xs) ⟨o::tail.events,tail.last⟩

theorem gather_iff : gather env w xs = some s ↔ Gathered env w xs s := by
  constructor
  · intro ok
    induction xs generalizing w s with
    | nil => cases ok; exact .nil
    | cons _ _ ih =>
      rw [gather] at ok
      obtain ⟨_,first,rest⟩ := unpack ok
      obtain ⟨_,tail,e⟩ := unpack rest
      cases e
      exact .cons (evaluate_iff.mp first) (ih tail)
  · intro ok
    induction ok with
    | nil => rfl
    | cons step _ ih => rw [gather,evaluate_iff.mpr step]; exact repack rfl (repack ih rfl)

theorem Gathered.memory (ok : Gathered env w xs s) (little : Bool) {h : Bytes}
    (seen : (area env.layout little).read h = w) :
    ∃ k, Serial (fmt env.layout) (area env.layout little) (s.events.map Observation.record) h k ∧
      (area env.layout little).read k = s.last := by
  induction ok generalizing h with
  | nil => exact ⟨_,.nil,seen⟩
  | cons step _ ih =>
    obtain ⟨ok,prior,checked,_⟩ := step.valid
    have first := seen.trans prior.symm
    have after := Record.observes checked (AtomicImmediate.sized ok little).2.1 first
    obtain ⟨k,serial,last⟩ := ih after
    exact ⟨k,.cons first checked serial,last⟩

theorem Gathered.size (ok : Gathered env w xs s) : s.events.length = xs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Gathered.sequential (ok : Gathered env w xs s) (member : r ∈ s.events) (little : Bool) :
    let event := r.record.event (fmt env.layout) (area env.layout little)
    event.order = .seqCst ∧ event.noTear = true := by
  induction ok with
  | nil => cases member
  | cons step _ ih =>
    cases member with
    | head => exact Record.sequential _ step.valid.2.2.2.1
    | tail _ mem => exact ih mem

end JsProof.Test262.AsyncAtomicImmediate
