import Test262TemplateStepsCollect

/-!
Compare the untagged interpolation, reset two global slots, resolve the
callee and request its template object before reading any tagged arguments.
Run the tag body only after the arguments finish.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateSteps
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open TemplateExpressions
open Compound.ArithmeticNumber (sum quotient)
open ArrowBindings (Store)

namespace Order
open TemplateValues (site)
open TemplateValues.Template (Request request request_iff base Live)

structure Case where
  first : Literal String
  text : Text
  second : Literal String
  expected : List V
  count : Nat
  deriving Lean.ToExpr, Repr

def prepared := FunctionNew.ordinary (beginScript ["tag","i","callCount"]) "tag" 4

def initial := do
  let h ← write prepared.2 "tag" (Objects.Value.object prepared.1)
  write h "i" (num 0)

def reset (h : Store) : Option Store := do
  let u ← write h "i" (num 0)
  let v ← write u "callCount" (num 0)
  guard (TemplateSteps.read v "tag" = some (Objects.Value.object prepared.1))
  pure v

def fresh (h : Store) : TemplateValues.Template.State := ⟨h,[]⟩

theorem empty_map (h) : (fresh h).Valid := by intro _ _ hit; cases hit

def execute (p : Case) : Option Store := do
  let h ← initial
  let (.normal text,t) ← Flow.evaluate numeric post p.first h | none
  guard (text = p.text)
  let u ← reset t
  let (i,w) ← request (fresh u) (site 0) base p.second.parts
  let (vs,v) ← collect post p.second.rest w.heap
  let (_,last) ← post "callCount" v
  guard (Objects.Value.object i :: vs = Objects.Value.object i :: p.expected)
  guard (TemplateSteps.read last "callCount" = some (num p.count))
  pure last

/-- After the template-object argument, the source body compares all
three named substitution parameters. The reader enforces three supplied
expressions and three parameters. -/
structure Steps (p : Case) (h t u : Store) (i : ObjectId) (w : TemplateValues.Template.State)
    (v last : Store) (old : Objects.Completion V) : Prop where
  start : initial = some h
  plain : Flow.Evaluates numeric Incremented p.first h (.normal p.text,t)
  resetSlots : reset t = some u
  template : Request (fresh u) (site 0) base p.second.parts i w
  args : Collected Incremented p.second.rest w.heap p.expected v
  call : Incremented "callCount" v (old,last)
  check : TemplateSteps.read last "callCount" = some (num p.count)

def Observed (p : Case) (last : Store) := ∃ h t u i w v old, Steps p h t u i w v last old

theorem execute_iff : execute p = some last ↔ Observed p last := by
  constructor
  · intro ok
    obtain ⟨h,start,ok⟩ := unpack ok
    obtain ⟨⟨c,t⟩,plain,ok⟩ := unpack ok
    cases c with
    | normal text =>
      obtain ⟨_,same,ok⟩ := unpack ok
      obtain ⟨u,resetSlots,ok⟩ := unpack ok
      obtain ⟨⟨i,w⟩,made,ok⟩ := unpack ok
      obtain ⟨⟨vs,v⟩,collected,ok⟩ := unpack ok
      obtain ⟨⟨old,y⟩,called,ok⟩ := unpack ok
      obtain ⟨_,compared,ok⟩ := unpack ok
      obtain ⟨_,count,ok⟩ := unpack ok
      cases ok
      rw [allowed same] at plain
      rw [(List.cons.inj (allowed compared)).2] at collected
      exact ⟨_,_,_,_,_,_,_,start,(Flow.evaluate_iff post_iff).mp plain,resetSlots,
        (request_iff (empty_map _)).mp made,(collect_iff post_iff).mp collected,
        (post_iff ..).mp called,allowed count⟩
    | _ => cases ok
  · rintro ⟨h,t,u,i,w,v,old,ok⟩
    exact repack ok.start (repack ((Flow.evaluate_iff post_iff).mpr ok.plain)
      (repack (permit rfl) (repack ok.resetSlots
        (repack ((request_iff (empty_map u)).mpr ok.template)
          (repack ((collect_iff post_iff).mpr ok.args) (repack ((post_iff ..).mpr ok.call)
            (repack (permit rfl) (repack (permit ok.check) rfl))))))))

theorem Steps.both (ok : Steps p h t u i w v last old) :
    (∃ args, Collected Incremented p.first.rest h args t ∧
      args.length + 1 = p.first.parts.length) ∧
    Live w.heap base i p.second.parts ∧ p.expected.length = p.second.rest.length ∧
    TemplateSteps.read last "i" = TemplateSteps.read v "i" := by
  refine ⟨order_preserved increment_primitive ok.plain,ok.template.live (empty_map _),
    ok.args.size,?_⟩
  have called := ok.call
  cases called with
  | number _ _ put => exact (readback put).2 "i" (by decide)

end Order

end JsProof.Test262.TemplateSteps
