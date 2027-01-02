import FlowClassStringPoisonCall

/-! Inspect the property and the registered handler without invoking it.
    Conversely, a measured throw of primitive text that increments the
    protected counter cannot be produced by any other kind of handler. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPoison.PoisonFlow
open Objects
open Values (Text)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms)
open StringScripts (State World Expected proto)
open StringScripts.StringFlow (Code OutcomeCode V allocate)
open StringFlags.FlagFlow (definePlan define_plan_iff allocation expect expect_iff)
open RegExpClosures.ClosureFlow (fetch_iff)

theorem marked {s : Frame} {f i msg}
    (hit : call s s.heap f (.object i) [] =
      some (.throwValue (.primitive (.text msg)),increment s.heap)) :
    handler s f = some ⟨true,msg⟩ := by
  rw [call] at hit
  cases found : handler s f with
  | none => rw [found] at hit; exact False.elim (ordinary hit)
  | some b =>
    rcases b with ⟨tick,reason⟩
    cases tick with
    | true => rw [found] at hit; cases hit; rfl
    | false =>
      rw [found] at hit
      have eq : s.heap = increment s.heap := congrArg Prod.snd (Option.some.inj hit)
      have count := congrArg (fun h : World => h.extra.count "poisoned") eq
      exact False.elim (Nat.succ_ne_self _ count.symm)

theorem monitor_iff {s} : monitor s = true ↔ Protected s := by
  refine ⟨protected_final,?_⟩
  rintro ⟨zero,i,f,msg,ref,seen,_,call,_⟩
  rw [monitor,ref]
  dsimp only
  rw [StringScripts.lookup_iff.mpr seen]
  dsimp only
  rw [marked call]
  exact decide_eq_true zero

abbrev ProgramCode := Flow.Linear.Code Frame

def heap : Flow.Linear.Cell Frame World where
  get := Frame.heap
  put := Frame.put
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def realm : Flow.Linear.Cell Frame StringFlags.Realm where
  get := Frame.realm
  put s r := {s with realm := r}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def watch : ProgramCode Unit := .read fun s => fetch s.poison fun i =>
  (heap.embed (RegExpMatch.AccessFlow.load i Conversion.toStringKey)).bind fun f =>
    fetch (handler s f) fun b => (expectTrue b.tick).bind fun _ =>
    expectTrue (decide (s.heap.extra.count "poisoned" = 0))

theorem watch_iff {s t} : Flow.Runs machine watch s () t ↔ Protected s ∧ t = s := by
  rw [watch,Flow.Runs.read_iff,fetch_iff]
  constructor
  · rintro ⟨i,ref,rest⟩
    obtain ⟨f,u,loaded,ready⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨h,get,eq⟩ := heap.frame.mp loaded
    obtain ⟨b,present,body⟩ := fetch_iff.mp ready
    obtain ⟨_,_,ticked,clean⟩ := Flow.Runs.bind_iff.mp body
    obtain ⟨tick,rfl⟩ := (Confirms.test ..).run.mp ticked
    obtain ⟨zero,rfl⟩ := (Confirms.test ..).run.mp clean
    rw [Flow.Linear.runs_iff,RegExpMatch.AccessFlow.load_effect] at get
    have same : s.heap = h := (RegExpExecReuse.preserved get).symm
    subst h
    rcases b with ⟨flag,msg⟩
    change flag = true at tick
    subst flag
    exact ⟨⟨of_decide_eq_true zero,i,f,msg,ref,StringMutation.read_iff.mp get,
      armed present s.heap (.object i)⟩,eq.symm⟩
  rintro ⟨⟨zero,i,f,msg,ref,get,_,result,_⟩,rfl⟩
  exact ⟨i,ref,.bind (heap.frame.mpr ⟨_,RegExpMatch.AccessFlow.reads.mpr get,rfl⟩)
    (fetch_iff.mpr ⟨_,marked result,.bind .done
      ((Confirms.test ..).run.mpr ⟨decide_eq_true zero,rfl⟩)⟩)⟩

end JsProof.Test262.StringPoison.PoisonFlow
