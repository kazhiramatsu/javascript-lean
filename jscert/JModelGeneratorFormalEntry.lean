import JModelGeneratorFormalCreate

/-!
The function, optional name observation and iterator creation use the
same heap. Body evaluation starts later, when the caller resumes it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorParameter
open Test262 Objects GeneratorFormal
open GeneratorMeta (Store key)
open Flow (Runs)
open Flow.Linear.Port (includeCode)
open GeneratorNext (memory)

abbrev initial : GeneratorFormal.State := ⟨.closed,realm⟩

def titleCheck (i : ObjectId) : Option Values.Text → Task Unit
  | none => .done ()
  | some title => inspect i (key "name") (.primitive (.text title))

def openCall (p : GeneratorFormal.Program) : Task ObjectId :=
  (includeCode memory (setup p.site)).bind fun id =>
  (titleCheck id p.title).bind fun _ =>
  (includeCode memory (create id)).bind fun it =>
    .read fun s => .write ⟨.start (compile p.formal),s.store⟩ (.done it)

variable {p : GeneratorFormal.Program} {site : Site} {i it : ObjectId}
  {t : GeneratorFormal.State} {b : GeneratorFormal.Binding} {name : Option Values.Text}

abbrev bound (b : GeneratorFormal.Binding) : GeneratorFormal.State := ⟨.closed,b.heap⟩

theorem prepared : Runs sys (includeCode memory (setup site)) initial i t ↔
    ∃ b, define site = some b ∧ i = b.id ∧ t = bound b := by
  rw [Flow.Linear.Port.runs]
  change (∃ h, Flow.Linear.effect (setup site) realm = some (i,h) ∧
      t = GeneratorPause.State.mk .closed h) ↔ _
  rw [installed]
  cases define site with
  | none =>
    exact ⟨fun ⟨_,bad,_⟩ => (by cases bad),fun ⟨_,bad,_⟩ => (by cases bad)⟩
  | some x =>
    constructor
    · rintro ⟨h,ok,rfl⟩
      cases ok
      exact ⟨x,rfl,rfl,rfl⟩
    · rintro ⟨_,ok,rfl,rfl⟩; cases ok; exact ⟨_,rfl,rfl⟩

theorem named : Runs sys (titleCheck b.id name) (bound b) () t ↔
    Matched b name ∧ bound b = t := by
  cases name with
  | none =>
    exact ⟨fun h => ⟨trivial,(Runs.done_iff.mp h).2⟩,
      fun h => Runs.done_iff.mpr ⟨rfl,h.2⟩⟩
  | some => exact inspected

theorem chamber : Runs sys (includeCode memory (create b.id)) (bound b) it t ↔
    ∃ h, iterator b = some (it,h) ∧ t = GeneratorPause.State.mk .closed h := by
  rw [Flow.Linear.Port.runs]
  exact exists_congr fun _ => and_congr (by rw [← created]; exact Iff.rfl) Iff.rfl

theorem started : Runs sys (openCall p) initial it t ↔ ∃ b h,
    define p.site = some b ∧ Matched b p.title ∧ iterator b = some (it,h) ∧
      t = GeneratorPause.State.mk (.start (compile p.formal)) h := by
  rw [openCall,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨b,chosen,rfl,rfl⟩ := prepared.mp first
    obtain ⟨⟨⟩,_,seen,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨ok,eq⟩ := named.mp seen
    cases eq
    obtain ⟨_,_,create,final⟩ := Runs.bind_iff.mp tail
    obtain ⟨h,constructed,rfl⟩ := chamber.mp create
    rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at final
    cases final.1
    exact ⟨b,h,chosen,ok,constructed,final.2.symm⟩
  · rintro ⟨b,h,chosen,ok,created,rfl⟩
    exact ⟨_,_,prepared.mpr ⟨_,chosen,rfl,rfl⟩,Runs.bind_iff.mpr
      ⟨(),_,named.mpr ⟨ok,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,chamber.mpr ⟨_,created,rfl⟩,.read (.write .done)⟩⟩⟩

end JsProof.JSCert.Registered.GeneratorParameter
