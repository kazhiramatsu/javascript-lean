import Test262AnnexPropertySyntax

/-!
Four ordered snapshots. Fresh globals are checked within eval. Existing globals also require an exact typeof observation and a second destructive property check after eval returns. Both assertion targets are obtained by fresh reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
open AnnexEval (V State Form Literal)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (key str repack unpack)
open AnnexEval (enter)

def observe (n : Literal) (s : State) : Option Unit := do
  let actual ← AnnexEval.get s .global .f
  guard (Properties.same actual n.value)

theorem observe_iff {n s} : observe n s = some () ↔ AnnexEval.get s .global .f = some n.value := by
  constructor
  · intro ok
    obtain ⟨_,read,ok⟩ := unpack ok
    rw [(Properties.same_iff ..).mp (GeneratorMeta.guarded ok)] at read
    exact read
  · intro ok
    exact repack ok (permit ((Properties.same_iff ..).mpr rfl))

def finish (r : Request) (v : V) (s : State) : Option State := do
  match r.initial.prior,r.last with
  | false,none => pure s
  | true,some n =>
    let found ← AnnexEval.get s .global .f
    let tag ← AnnexEval.evaluate s found .functionType
    guard (Properties.same tag n.value)
    probe r.initial.flags false v s
  | _,_ => none

inductive Finished (v : V) (s : State) : Request → State → Prop where
  | endEval : r.initial.prior = false → r.last = none → Finished v s r s
  | checked : r.initial.prior = true → r.last = some n →
      AnnexEval.get s .global .f = some x →
      AnnexEval.evaluate s x .functionType = some n.value →
      Probe r.initial.flags false v s t → Finished v s r t

theorem finish_iff {r v s t} : finish r v s = some t ↔ Finished v s r t := by
  constructor
  · intro ok
    cases a : r.initial.prior <;> cases b : r.last <;> rw [finish,a,b] at ok
    · cases ok
      exact .endEval a b
    · cases ok
    · cases ok
    · obtain ⟨_,lookup,ok⟩ := unpack ok
      obtain ⟨_,tag,ok⟩ := unpack ok
      obtain ⟨_,tested,ok⟩ := unpack ok
      rw [(Properties.same_iff ..).mp (GeneratorMeta.guarded tested)] at tag
      exact .checked a b lookup tag (probe_iff.mp ok)
  · intro ok
    cases ok with
    | endEval a b => rw [finish,a,b]; rfl
    | checked a b lookup tag done =>
      rw [finish,a,b]
      exact repack lookup (repack tag (repack (permit ((Properties.same_iff ..).mpr rfl)) (probe_iff.mpr done)))

def execute (p : Program) : Option State := do
  let k := p.input.initial
  let form := p.body.form
  let s ← prepare k form
  observe p.body.expected s
  let t ← probe k.flags k.prior k.value s
  let u ← publish k.flags form t
  let out ← finish p.input (enter t .undef).localF u
  guard (out.globals.own (key "_f") = additional form)
  pure out

structure Steps (p : Program) (s t u out : State) : Prop where
  ready : Prepared p.input.initial p.body.form s
  checked : AnnexEval.get s .global .f = some p.body.expected.value
  verified : Probe p.input.initial.flags p.input.initial.prior p.input.initial.value s t
  activated : Published p.input.initial.flags p.body.form t u
  terminal : Finished (enter t .undef).localF u p.input out
  alternate : out.globals.own (key "_f") = additional p.body.form

theorem execute_iff {p out} : execute p = some out ↔ ∃ s t u, Steps p s t u out := by
  constructor
  · intro ok
    obtain ⟨_,a,ok⟩ := unpack ok
    obtain ⟨⟨⟩,b,ok⟩ := unpack ok
    obtain ⟨_,c,ok⟩ := unpack ok
    obtain ⟨_,d,ok⟩ := unpack ok
    obtain ⟨_,e,ok⟩ := unpack ok
    obtain ⟨_,f,ok⟩ := unpack ok
    cases ok
    exact ⟨_,_,_,prepare_iff.mp a,observe_iff.mp b,probe_iff.mp c,publish_iff.mp d,
      finish_iff.mp e,allowed f⟩
  · rintro ⟨_,_,_,steps⟩
    exact repack (prepare_iff.mpr steps.ready) (repack (observe_iff.mpr steps.checked)
      (repack (probe_iff.mpr steps.verified) (repack (publish_iff.mpr steps.activated)
        (repack (finish_iff.mpr steps.terminal) (repack (permit steps.alternate) rfl)))))

def check (p : Program) := (execute p).isSome

def Observed (p : Program) := ∃ s t u out, Steps p s t u out

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    cases done : execute p with
    | none => rw [check,done] at ok; cases ok
    | some _ =>
      obtain ⟨_,_,_,steps⟩ := execute_iff.mp done
      exact ⟨_,_,_,_,steps⟩
  · rintro ⟨_,_,_,_,steps⟩
    rw [check,execute_iff.mpr ⟨_,_,_,steps⟩]
    rfl

end JsProof.Test262.AnnexProperty
