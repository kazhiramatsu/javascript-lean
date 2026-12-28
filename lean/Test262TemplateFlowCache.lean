import Test262TemplateFlowChain

/-!
Re-enter a tagged template while advancing the mutable site counter. The captured tag appends the template to the cache. Identity does not depend on the numeric substitution value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFlow
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open TemplateTags (assign_read)

open Objects.Iteration

namespace Cache

def caller := FunctionNew.ordinary ArrowBindings.initial "sameSite" 0
def tag := FunctionNew.ordinary caller.2 "tag" 1
def list := tag.2.allocate (Objects.Arrays.build (some base) 0 [])
def start : State := ⟨list.2,[]⟩

def init (site : Nat) : Option Frame := do
  let g := VariableHoist.allocate false (["sameSite","tag","expect","cache","site"].map key)
  let g ← assign g "sameSite" (.object caller.1)
  let g ← assign g "tag" (.object tag.1)
  let g ← assign g "cache" (.object list.1)
  let g ← assign g "site" (num site)
  guard (global g "expect" = some Objects.Value.undef)
  guard (global g "sameSite" = some (Objects.Value.object caller.1))
  guard (global g "tag" = some (Objects.Value.object tag.1))
  pure ⟨start,g,site,tag.1⟩

theorem init_state (ok : init n = some f) :
    Coherent f.world ∧ f.cursor = n ∧ f.callee = tag.1 ∧
      global f.vars "expect" = some Objects.Value.undef := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,expect,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok
  exact ⟨TemplateCache.empty _,rfl,rfl,allowed expect⟩

inductive Operand where
  | post | constant (n : Nat)
  deriving Lean.ToExpr

def Operand.after : Operand → Nat → Nat
  | .post,n => n+1
  | .constant _,n => n

def Operand.value : Operand → Nat → V
  | .post,n => num n
  | .constant v,_ => num v

def substitution (a : Operand) (f : Frame) : Option (V × Object) :=
  match a with
  | .post => do pure (num f.cursor,← increment f.vars "site" f.cursor)
  | .constant n => some (num n,f.vars)

inductive Substituted (f : Frame) : Operand → V → Object → Prop where
  | post : Increment f.vars "site" f.cursor t → Substituted f .post (num f.cursor) t
  | literal : Substituted f (.constant n) (num n) f.vars

theorem substitution_iff :
    substitution a f = some (v,g) ↔ Substituted f a v g := by
  constructor
  · intro ok
    cases a with
    | post =>
      obtain ⟨_,inc,ok⟩ := unpack ok
      cases ok
      exact .post (increment_iff.mp inc)
    | constant => cases ok; exact .literal
  · intro ok
    cases ok with
    | post inc => exact repack (increment_iff.mpr inc) rfl
    | literal => rfl

def remember (g : Object) (i : ObjectId) : Option Object := do
  let old ← global g "expect"
  if GeneratorMeta.truth old then pure g else assign g "expect" (.object i)

inductive Remembered (g : Object) (i : ObjectId) : Object → Prop where
  | keep : global g "expect" = some old → GeneratorMeta.truth old = true → Remembered g i g
  | set : global g "expect" = some old → GeneratorMeta.truth old = false →
    assign g "expect" (.object i) = some t → Remembered g i t

theorem remember_iff : remember g i = some t ↔ Remembered g i t := by
  constructor
  · intro ok
    obtain ⟨old,read,ok⟩ := unpack ok
    cases hit : GeneratorMeta.truth old with
    | true => rw [hit] at ok; cases ok; exact .keep read hit
    | false => rw [hit] at ok; exact .set read hit ok
  · intro seen
    cases seen with
    | keep read yes => exact repack read (by rw [yes]; rfl)
    | set read no written => exact repack read (by rw [no]; exact written)

def visit (op : Operand) (f : Frame) (u : State) (i : ObjectId) : Option Frame := do
  let (_,g) ← substitution op f
  let t ← remember g i
  guard (global t "cache" = some (Objects.Value.object list.1))
  let h ← Append.push u.heap list.1 [.object i]
  pure ⟨⟨h,u.cache⟩,t,op.after f.cursor,f.callee⟩

structure Visited (op : Operand) (f : Frame) (u : State) (i : ObjectId) (t : Frame) : Prop where
  actual : ∃ g, Substituted f op (op.value f.cursor) g ∧ Remembered g i t.vars
  resolved : global t.vars "cache" = some (Objects.Value.object list.1)
  pushed : Append.push u.heap list.1 [.object i] = some t.world.heap
  retained : t.world.cache = u.cache
  post : t.cursor = op.after f.cursor
  next : t.callee = f.callee

theorem visit_iff : visit op f u i = some t ↔ Visited op f u i t := by
  constructor
  · intro ok
    obtain ⟨⟨v,g⟩,value,ok⟩ := unpack ok
    obtain ⟨r,save,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨h,push,ok⟩ := unpack ok
    cases ok
    have expr := substitution_iff.mp value
    have same : v = op.value f.cursor := by cases expr <;> rfl
    cases same
    exact ⟨⟨_,expr,remember_iff.mp save⟩,allowed read,push,rfl,rfl,rfl⟩
  · rintro ⟨⟨g,value,save⟩,read,push,ret,counter,fn⟩
    refine repack (substitution_iff.mpr value) (repack (remember_iff.mpr save)
      (repack (permit read) (repack push ?_)))
    rw [← ret,← counter,← fn]
    rfl

theorem Visited.advances (ok : Visited op f u i t) : Advance u t.world := by
  have push := TemplateCacheLoop.push_advance (w := u) ok.pushed
  rw [← ok.retained] at push
  exact push

def machine : Interpreter Operand :=
  ⟨visit,Visited,fun _ _ _ _ _ => visit_iff,fun step => step.advances⟩

end Cache

end JsProof.Test262.TemplateFlow
