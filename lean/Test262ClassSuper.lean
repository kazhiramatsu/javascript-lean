import Test262ClassSuperConstruct

/-!
Full-source judgment for calls, property access and assignment.
The enclosing script mode is supplied to the outer assignment. Method
and constructor bodies always execute in their strict class context.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassSuper
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Objects.Compound.Property (Expression Hooks)
open SuperMethod (Scope Name)
open JsProof.Test262.Runtime (Lexeme)

theorem After.lifecycle {d : Constructor} {t : World} (ok : After d t) :
    ∃ base cls h self u w z, d.setup = some (base,cls,h) ∧
      SuperCall.Evaluates (Delete.operations base cls.ctor) cls.ctor h (.normal self,u) ∧
      Delete.current u = some (.normal (.object self),u) ∧
      ClassDefault.increment u "calls" = some w ∧
      SuperMethod.Gets plain ⟨cls.prototype,self,true⟩ getterName w (num d.seen) z ∧
      SuperErrors.finishDerived z = some (.normal (.object self),t) ∧
      ObjectBox.lookup t "calls" = some (num d.count) := by
  obtain ⟨base,cls,h,self,u,w,z,setup,made,increment,bound,get,finish,count⟩ := ok
  obtain ⟨ran,binding,_⟩ := Delete.constructed made
  refine ⟨_,_,_,_,_,_,_,setup,ran,binding,increment,SuperMethod.get_iff.mp ?_,finish,count⟩
  rw [SuperRef.evaluate,SuperRef.resolve,Delete.current,bound] at get
  exact get

def External (strict : Bool) (s : Site) (p : Trial) (v : V) (t : World) : Member → Prop
  | .method =>
    Get (callback s p) s.heap s.scope.self p.memberKey (.object s.scope.self) s.heap.nodes.length
      (.normal (.object s.child),s.heap) ∧
    callback s p s.child (.object s.scope.self) [] s.heap = (.normal v,t)
  | .getter =>
    Get (callback s p) s.heap s.scope.self p.memberKey (.object s.scope.self) s.heap.nodes.length
      (.normal v,t)
  | .setter n arg want => Objects.Assignment.Executes (assignment s p strict n) s.heap (.normal (num n),t) ∧
    num n = num arg ∧ v = num want

theorem dispatch {s : Site} {p : Trial} {t : World} {v : V}
    (found : Entered s p) (ran : Body s p s.heap v t) (strict : Bool) :
    External strict s p v t p.child := by
  cases k : p.child with
  | method => exact method_call k found ran
  | getter => exact accessor_get k found ran
  | setter _ _ _ => exact setter_expression k found ran strict

def Trial.run (p : Trial) : Option World := do
  let s ← p.setup
  guard (s.enter p)
  let (v,t) ← s.body p s.heap
  guard (decide (p.child.value v = num p.observed))
  return t

def Trial.Passed (strict : Bool) (p : Trial) (t : World) :=
  ∃ s v, p.setup = some s ∧ Entered s p ∧ Body s p s.heap v t ∧
    External strict s p v t p.child ∧ p.child.value v = num p.observed

theorem trial_iff {p : Trial} {strict : Bool} {t : World} : p.run = some t ↔ p.Passed strict t := by
  constructor
  · intro ok
    obtain ⟨s,setup,ok⟩ := unpack ok
    obtain ⟨_,enter,ok⟩ := unpack ok
    obtain ⟨⟨v,_⟩,read,ok⟩ := unpack ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    have found := enter_iff.mp (guarded enter)
    have ran := body_iff.mp read
    exact ⟨s,v,setup,found,ran,dispatch found ran strict,of_decide_eq_true (guarded seen)⟩
  · rintro ⟨s,v,setup,found,ran,_,seen⟩
    unfold Trial.run
    refine repack setup (repack (by rw [enter_iff.mpr found];rfl) (repack (body_iff.mpr ran) ?_))
    exact repack (by rw [decide_eq_true seen];rfl) rfl

def Program.run (_ : Bool) : Program → Option World
  | .early expected => ClassSuper.early expected
  | .after d => d.after
  | .member p => p.run

def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (strict : Bool) : Program → World → Prop
  | .early expected,t => Early expected t
  | .after d,t => After d t
  | .member p,t => p.Passed strict t

variable {strict : Bool} {p : Program} {h : World}

theorem run_iff : p.run strict = some h ↔ Passed strict p h := by
  cases p with
  | early _ => exact early_iff
  | after _ => exact after_iff
  | member _ => exact trial_iff

theorem check_iff : p.check strict = true ↔ ∃ last, Passed strict p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok; cases ok
    | some last => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

theorem Passed.unique {u : World} (a : Passed strict p h) (b : Passed strict p u) :
    h = u := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  rw [Program.both,Bool.and_eq_true] at checked
  cases mode with
  | false => exact pass bind comment lex read checked.1
  | true => exact pass bind comment lex read checked.2
end JsProof.Test262.ClassSuper
