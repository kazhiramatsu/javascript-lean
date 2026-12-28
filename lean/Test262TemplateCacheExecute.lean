import Test262TemplateCacheCompile

/-!
Carry both template captures through the intervening global assignments.
The second site's classification is not taken from the expected assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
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
open Invoke (Code Env Arg closure allocated invoke Called invoke_iff)

def nullValue := Objects.Value.primitive .null

def nonNull (g : Object) (name : String) : Option Unit := do
  let v ← global g name
  guard (v ≠ nullValue)

def assertWhen (test : Bool) (g : Object) (name : String) :=
  if test then nonNull g name else some ()

/-- Capture the first value before clearing previousObject. The source
performs its first non-null assertion in one of two positions. -/
def save (early : Bool) (g : Object) : Option Object := do
  assertWhen early g "previousObject"
  let v ← global g "previousObject"
  let t ← assign g "firstObject" v
  assertWhen (!early) t "firstObject"
  let u ← assign t "previousObject" nullValue
  guard (global u "firstObject" = some v ∧ global u "previousObject" = some nullValue)
  pure u

theorem saved (ok : save early g = some u) (read : global g "previousObject" = some v) :
    global u "firstObject" = some v ∧ global u "previousObject" = some nullValue := by
  unfold save at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,seen,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,data,ok⟩ := unpack ok
  cases ok
  cases Option.some.inj (read.symm.trans seen)
  exact allowed data

def compare (p : Program) (g : Object) (old : ObjectId) : Option Unit := do
  assertWhen p.nonNullChecks g "previousObject"
  let found ← global g "previousObject"
  let first ← global g "firstObject"
  guard (first = .object old)
  guard (Test262.Properties.same found first = p.expectSame)

theorem compared {p : Program} (ok : compare p g i = some ())
    (latest : global g "previousObject" = some (.object j)) :
    global g "firstObject" = some (.object i) ∧ (p.expectSame = true ↔ i = j) := by
  unfold compare at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,read,ok⟩ := unpack ok
  obtain ⟨_,first,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  cases Option.some.inj (latest.symm.trans read)
  cases allowed same
  refine ⟨first,?_⟩
  rw [← allowed ok,Test262.Properties.same_iff]
  exact ⟨fun eq => (Objects.Value.object.inj eq).symm,fun eq => congrArg _ eq.symm⟩

structure Trial where
  start : Start
  first : Capture
  middle : Object
  compiledBody : Code
  second : Capture

def execute (p : Program) : Option Trial := do
  let s ← prepare p
  let a ← capture s.tag s.global (s.enter p.caller) false original p.body
  let g ← save p.nonNullChecks a.after
  let body ← p.following
  let b ← capture s.tag g (p.reenter a.call.world) p.later.usesFormals p.later.location body
  compare p b.after a.call.pointer
  pure ⟨s,a,g,body,b⟩

structure Reached (p : Program) (r : Trial) : Prop where
  start : prepare p = some r.start
  first : Captured r.start.tag r.start.global (r.start.enter p.caller) false original p.body r.first
  saved : save p.nonNullChecks r.first.after = some r.middle
  source : Next p.body p.later r.compiledBody
  second : Captured r.start.tag r.middle (p.reenter r.first.call.world) p.later.usesFormals
    p.later.location r.compiledBody r.second
  checked : compare p r.second.after r.first.call.pointer = some ()

theorem reentry {p : Program} {s : Start}
    (step : Captured s.tag s.global (s.enter p.caller) false original p.body a) :
    Coherent (p.reenter a.call.world) :=
  (p.advance _).coherent ((advance step.invoked.issued).coherent (s.coherent _))

theorem execute_iff : execute p = some r ↔ Reached p r := by
  constructor
  · intro ok
    obtain ⟨s,start,ok⟩ := unpack ok
    obtain ⟨a,first,ok⟩ := unpack ok
    obtain ⟨g,save,ok⟩ := unpack ok
    obtain ⟨code,source,ok⟩ := unpack ok
    obtain ⟨b,second,ok⟩ := unpack ok
    obtain ⟨result,done,ok⟩ := unpack ok
    cases result
    cases ok
    have f := (capture_iff (s.coherent _)).mp first
    exact ⟨start,f,save,following_iff.mp source,(capture_iff (reentry f)).mp second,done⟩
  · intro ok
    exact repack ok.start (repack ((capture_iff (r.start.coherent _)).mpr ok.first)
      (repack ok.saved (repack (following_iff.mpr ok.source)
        (repack ((capture_iff (reentry ok.first)).mpr ok.second) (repack ok.checked rfl)))))

end JsProof.Test262.TemplateCache
