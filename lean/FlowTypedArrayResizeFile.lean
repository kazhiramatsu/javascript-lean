import FlowTypedArrayResizeIteration

/-!
The three resource bits are independent. They may also vary between
element kinds. The source profile is unchanged, including the direct
constructor helper, optional Float16 and the two lexer cuts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayResizeComposition
open Objects TypedArrays Flow.Linear TypedArrayFamily TypedArrayStates TypedArrayResize
open TypedArraySetup (Extent)
open DataViews (Bytes)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
variable {s : Setup} {k : Element} {item : Step} {resources le : Bool}
  {p : TypedArrayResize.Program} {fb : Calls Unit} {r : Schedule} {ev : Event}
  {h : History} {strict : Bool}
variable {a t : State}


open TypedArrayVisits (visit visit_iff)
variable {flags : Features} {half : Bool}

def program (p : TypedArrayResize.Program) (flags : Features) (half le : Bool)
    (fb : Calls Unit) (policy : Element → Schedule) : Code Unit (List Element) :=
  Flow.Linear.require (p.valid = true) <|
  (headers p {}).bind fun _ =>
  Flow.Linear.require (flags.direct = [.passthrough]) <|
    visit (fun k => callback fb p le (policy k) k) (p.family.elements half)

theorem program_iff {policy : Element → Schedule} :
    Trace (program p flags half le fb policy) () (p.family.elements half) () ↔
      p.valid = true ∧ Headers p ∧ flags.direct = [.passthrough] ∧
        ∀ k ∈ p.family.elements half, Trace (callback fb p le (policy k) k) () () () := by
  rw [program,required,followed,headers_iff,required,visit_iff,and_iff_right rfl]

def File (p : TypedArrayResize.Program) : Prop :=
  ∀ flags half le fb policy, Trace (program p flags half le fb policy) ()
    (p.family.elements half) ()

theorem file_iff : File p ↔ Verified p := by
  constructor
  · intro all
    let fb : Calls Unit := fun _ _ _ h => (.typeError,h)
    let policy : Element → Schedule := fun _ => ⟨false,false,false⟩
    obtain ⟨ok,hdr,_⟩ := program_iff.mp (all ⟨false,false,false⟩ false false fb policy)
    refine ⟨ok,hdr,fun flags half => ⟨(program_iff.mp (all flags half false fb policy)).2.2.1,
      p.family.nonempty _,visits_iff.mpr ?_⟩⟩
    exact fun k member => (checked_iff (fb:=fb) (le:=false) ok).mp fun r =>
      (program_iff.mp (all flags half false fb (fun _ => r))).2.2.2 k member
  · intro ok flags half le fb policy
    obtain ⟨direct,_,visits⟩ := ok.helper flags half
    exact program_iff.mpr ⟨ok.allowed,ok.headers,direct,fun k member =>
      (checked_iff ok.allowed).mpr (visits_iff.mp visits k member) (policy k)⟩

theorem each (ok : File p) (member : p.family.contains k = true)
    (fb : Calls Unit) (le : Bool) (r : Schedule) :
    ∃ h t, Trace (trial fb p k le r) () (h,t) () ∧ ZeroBlock t.bytes ∧
      ∀ h' t', Trace (trial fb p k le r) () (h',t') () → h' = h ∧ t' = t := by
  have done := file_iff.mp ok
  obtain ⟨h,run,unique⟩ := done.each member r
  have trialRun : Trace (trial fb p k le r) () (h,finish p.setup k le h DataViews.zeros) () :=
    (trial_iff done.allowed).mpr ⟨run,rfl⟩
  refine ⟨h,_,trialRun,trial_keeps_zero done.allowed trialRun,?_⟩
  intro h' t' another
  obtain ⟨other,rfl⟩ := (trial_iff done.allowed).mp another
  cases unique h' other
  exact ⟨rfl,rfl⟩

theorem check_iff : check p = true ↔ File p := verified_iff.trans file_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ File p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TypedArrayResize.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayResize.Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.TypedArrayResizeComposition
