import Test262TemplateFlowRun

/-!
A chain uses the result of the preceding call as its next tag. Each call compares the cooked element to expected[callCount], increments a safe counter and returns the original tag.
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

open Compound.ArithmeticNumber (sum)

def increment (g : Object) (name : String) (n : Nat) : Option Object := do
  guard (global g name = some (num n))
  guard (n < 9007199254740991)
  guard (sum (.ofNat n) (.ofNat 1) = some (.ofNat (n+1)))
  assign g name (num (n+1))

structure Increment (g : Object) (name : String) (n : Nat) (u : Object) : Prop where
  old : global g name = some (num n)
  exactNat : n < 9007199254740991
  add : sum (.ofNat n) (.ofNat 1) = some (.ofNat (n+1))
  written : assign g name (num (n+1)) = some u

theorem increment_iff : increment g name n = some u ↔ Increment g name n u := by
  constructor
  · intro ok
    obtain ⟨_,value,ok⟩ := unpack ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨_,add,write⟩ := unpack ok
    exact ⟨allowed value,allowed bound,allowed add,write⟩
  · rintro ⟨value,bound,add,write⟩
    exact repack (permit value) (repack (permit bound) (repack (permit add) write))

theorem Increment.stored (ok : Increment g name n u) : global u name = some (num (n+1)) :=
  assign_read ok.written

namespace Chain

structure Program where
  expected : List Text
  calls : List Segment
  count : Nat
  deriving Lean.ToExpr

def entry (p : Program) : Option Frame := do
  let g := VariableHoist.allocate false (["callCount","expected","tag","result"].map key)
  let g ← assign g "callCount" (num 0)
  let (a,h) ← ArrowBindings.array ArrowBindings.initial
    (p.expected.map (fun s => Objects.Value.primitive (.text s)))
  let g ← assign g "expected" (.object a)
  let (tag,t) := FunctionNew.ordinary h "tag" 1
  let g ← assign g "tag" (.object tag)
  guard (global g "tag" = some (Objects.Value.object tag))
  pure ⟨⟨t,[]⟩,g,0,tag⟩

theorem ready (ok : entry p = some f) :
    Coherent f.world ∧ f.cursor = 0 ∧ global f.vars "tag" = some (.object f.callee) := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,tag,ok⟩ := unpack ok
  cases ok
  exact ⟨TemplateCache.empty _,rfl,allowed tag⟩

def read (h : Store) (id i : Nat) :=
  property h (.object id) (indexKey i)

def body (_ : Unit) (f : Frame) (u : State) (i : ObjectId) : Option Frame := do
  let .object array ← global f.vars "expected" | none
  let v ← read u.heap i 0
  guard (global f.vars "callCount" = some (num f.cursor))
  guard (read u.heap array f.cursor = some v)
  let g ← increment f.vars "callCount" f.cursor
  guard (global g "tag" = some (Objects.Value.object f.callee))
  pure ⟨u,g,f.cursor+1,f.callee⟩

structure Returned (_ : Unit) (f : Frame) (u : State) (i : ObjectId) (t : Frame) : Prop where
  equals : ∃ array v, global f.vars "expected" = some (.object array) ∧
    read u.heap i 0 = some v ∧ read u.heap array f.cursor = some v
  incremented : Increment f.vars "callCount" f.cursor t.vars
  sameTag : global t.vars "tag" = some (.object f.callee)
  next : t = ⟨u,t.vars,f.cursor+1,f.callee⟩

theorem returned_iff : body action f u i = some t ↔ Returned action f u i t := by
  constructor
  · intro ok
    obtain ⟨v,a,ok⟩ := unpack ok
    cases v with
    | object array =>
      obtain ⟨v,actual,ok⟩ := unpack ok
      obtain ⟨_,_,ok⟩ := unpack ok
      obtain ⟨_,same,ok⟩ := unpack ok
      obtain ⟨g,inc,ok⟩ := unpack ok
      obtain ⟨_,tag,ok⟩ := unpack ok
      cases ok
      exact ⟨⟨_,_,a,actual,allowed same⟩,increment_iff.mp inc,allowed tag,rfl⟩
    | _ => cases ok
  · rintro ⟨⟨array,v,hit,actual,same⟩,inc,tag,eq⟩
    exact repack hit (repack actual (repack (permit inc.old) (repack (permit same)
      (repack (increment_iff.mpr inc) (repack (permit tag) (congrArg some eq.symm))))))

def machine : Interpreter Unit :=
  ⟨body,Returned,fun _ _ _ _ _ => returned_iff,fun r => by
    have eq := congrArg Frame.world r.next
    exact eq.symm ▸ Advance.refl _⟩

theorem invoked (path : Trace machine xs f ids z) :
    z.callee = f.callee ∧ z.cursor = f.cursor + xs.length := by
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x f i u t xs ids z one _ ih =>
    have ret : Returned x.action f u i t := one.effects
    have callee := congrArg Frame.callee ret.next
    refine ⟨ih.1.trans callee,?_⟩
    have moved : t.cursor = f.cursor+1 := congrArg Frame.cursor ret.next
    rw [ih.2,moved,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

end Chain

end JsProof.Test262.TemplateFlow
