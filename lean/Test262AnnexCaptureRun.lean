import Test262AnnexCaptureOpen

/-!
The original Script performs three calls. First f, then the captured initialBV, then the outer f or varBinding. The second call rewrites initialBV while the target is already held. The central comparison runs after both first calls and before the third.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexCapture
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get invoke)
open AnnexBarrier (Layer Eligible Entered Cell names prepare enterBlock enter_iff prepare_iff)
open ScopeEval (allowed)
open AnnexProperty (permit)
open AnnexParameter (Slot store Stored stored_iff assertValue asserted_iff)
open AnnexScript (Saved)

def compare (x : Frame) (actual expected : V) : Option Frame := do
  guard (Properties.same actual expected)
  pure (bump x)

theorem compare_iff : compare x a b = some t ↔ a = b ∧ t = bump x := by
  constructor
  · intro ok
    obtain ⟨_,test,eq⟩ := unpack ok
    exact ⟨(Properties.same_iff ..).mp (allowed test),(Option.some.inj eq).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact repack (permit ((Properties.same_iff ..).mpr rfl)) rfl

def execute (p : Program) (x : Frame) : Option Frame := do
  let receiver ← get x.state p.home .f
  let (_,a) ← call p.assigned receiver x
  let exposed := release p.home a
  let initialBV ← AnnexEval.own exposed.state.globals "initialBV"
  let (r,b) ← call p.assigned initialBV exposed
  let y ← compare b r p.first.value
  let currentBV ← AnnexEval.own y.state.globals "currentBV"
  let z ← compare y currentBV p.current.value
  let exported ← exportRef p.home z.state
  let (v,c) ← call p.assigned exported z
  compare c v p.last.value

structure Steps (p : Program) (x a b c : Frame) : Prop where
  first : ∃ fn value, get x.state p.home .f = some fn ∧ Called p.assigned fn x value a
  second : ∃ fn, AnnexEval.own (release p.home a).state.globals "initialBV" = some fn ∧
    Called p.assigned fn (release p.home a) p.first.value b
  current : AnnexEval.own (bump b).state.globals "currentBV" = some p.current.value
  third : ∃ fn, exportRef p.home (bump (bump b)).state = some fn ∧
    Called p.assigned fn (bump (bump b)) p.last.value c

theorem execute_iff : execute p x = some out ↔ ∃ a b c, Steps p x a b c ∧ out = bump c := by
  constructor
  · intro ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨⟨_,a⟩,one,ok⟩ := unpack ok
    obtain ⟨_,saved,ok⟩ := unpack ok
    obtain ⟨⟨r,b⟩,two,ok⟩ := unpack ok
    obtain ⟨_,test,ok⟩ := unpack ok
    obtain ⟨rfl,rfl⟩ := compare_iff.mp test
    obtain ⟨_,value,ok⟩ := unpack ok
    obtain ⟨_,middle,ok⟩ := unpack ok
    obtain ⟨rfl,rfl⟩ := compare_iff.mp middle
    obtain ⟨_,look,ok⟩ := unpack ok
    obtain ⟨⟨_,c⟩,three,last⟩ := unpack ok
    obtain ⟨rfl,rfl⟩ := compare_iff.mp last
    exact ⟨a,b,c,⟨⟨_,_,read,call_iff.mp one⟩,⟨_,saved,call_iff.mp two⟩,
      value,_,look,call_iff.mp three⟩,rfl⟩
  · rintro ⟨_,_,_,steps,rfl⟩
    obtain ⟨_,_,read,one⟩ := steps.first
    obtain ⟨_,saved,two⟩ := steps.second
    obtain ⟨_,look,three⟩ := steps.third
    exact repack read (repack (call_iff.mpr one) (repack saved (repack (call_iff.mpr two)
      (repack (compare_iff.mpr ⟨rfl,rfl⟩) (repack steps.current
      (repack (compare_iff.mpr ⟨rfl,rfl⟩) (repack look (repack (call_iff.mpr three)
      (compare_iff.mpr ⟨rfl,rfl⟩)))))))))

def run (p : Program) : Option Frame := do execute p (← start p)

def Runs (p : Program) (z : Frame) :=
  ∃ s t u x a b c, Opened p s t u x ∧ Steps p x a b c ∧ z = bump c

theorem run_iff : run p = some z ↔ Runs p z := by
  constructor
  · intro ok
    obtain ⟨x,init,run⟩ := unpack ok
    obtain ⟨_,_,_,ready⟩ := start_iff.mp init
    obtain ⟨_,_,_,steps,last⟩ := execute_iff.mp run
    exact ⟨_,_,_,x,_,_,_,ready,steps,last⟩
  · rintro ⟨_,_,_,_,_,_,_,init,steps,rfl⟩
    exact repack (start_iff.mpr ⟨_,_,_,init⟩) (execute_iff.mpr ⟨_,_,_,steps,rfl⟩)

theorem Runs.unique (one : Runs p z) (two : Runs p t) : z = t :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

end JsProof.Test262.AnnexCapture
