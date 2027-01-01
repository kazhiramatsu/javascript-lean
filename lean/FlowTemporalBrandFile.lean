import FlowTemporalBrandAttempts

/-!
Capture, argument preparation, and the ordered calls form one Flow
plan. The verification quantifies over both arbitrary live heaps and
arbitrary Script globals. The converse uses a concrete live realm, so
invalid argument preparation cannot pass vacuously.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBrandComposition
open Objects Objects.Temporal TemporalBrand
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalBrand.Realm} {s : Site} {strict : Bool} {global : Object}
  {p : TemporalBrand.Program} {v : V} {i : ObjectId}

open TemporalLex (Tokens lexAll)

def compile (strict : Bool) (global : Object) (r : TemporalBrand.Realm)
    (p : TemporalBrand.Program) : Code S Unit :=
  seq (resolve strict global r p.site) <|
    (prepare strict global r p.argument).bind fun args =>
      trials r p.site args p.receivers

def Executes (strict : Bool) (global : Object) (r : TemporalBrand.Realm)
    (p : TemporalBrand.Program) (w t : World S) : Prop :=
  TemporalWorld.Trace (compile strict global r p) w () t

theorem sound (live : Live r p.site w) (ran : Executes strict global r p w t) :
    ∃ a args b, Resolved strict r p.site w a ∧ Prepared strict r a p.argument (values args) b ∧
      Retained b p.argument args ∧ Attempts r p.site p.argument (values args) b p.receivers t ∧
      w.extendsHeap t := by
  obtain ⟨_,first,rest⟩ := seq_iff.mp (trace_iff.mp ran)
  obtain ⟨args,_,second,last⟩ := Runs.bind_iff.mp rest
  have captured := resolve_sound live first
  obtain ⟨made,pres,stable⟩ := prepare_sound second
  have before := World.append captured.2.2.2.2.2 pres
  have calls := (trials_iff (live.bare.preserved before) stable).mp last
  exact ⟨_,args,_,captured,made,stable,calls,World.append before (effects calls).1⟩

theorem complete (live : Live r p.site w) (arg : safe p.argument = true)
    (valid : p.receivers.all (Receiver.invalid p.site.gate) = true) :
    ∃ t, Executes strict global r p w t := by
  obtain ⟨a,first,captured⟩ :=
    resolve_ok (sys := system) (strict := strict) (global := global) live
  obtain ⟨args,b,second⟩ := prepare_ok (sys := system) (w := a) (strict := strict)
    (global := global) (r := r) arg
  obtain ⟨made,pres,stable⟩ := prepare_sound second
  have bare := live.bare.preserved (World.append captured.2.2.2.2.2 pres)
  have load : Remains b p.argument (values args) :=
    fun u more => (arguments_ok (sys := system) (stable u more)).2
  obtain ⟨t,calls,_⟩ := attempts bare load valid
  exact ⟨t,trace_iff.mpr (Runs.bind first (Runs.bind second
    ((trials_iff bare stable).mpr calls)))⟩

theorem unique (first : Executes strict global r p w t) (second : Executes strict global r p w u) :
    t = u := (TemporalWorld.unique first second).2

theorem any_member {A : Type} {xs : List A} {x : A} {f : A → Bool}
    (mem : x ∈ xs) (ok : f x = true) : xs.any f = true := by
  induction mem with
  | head => rw [List.any_cons,ok,Bool.true_or]
  | tail _ _ ih => rw [List.any_cons,ih,Bool.or_true]

theorem admitted (ok : s.Listed) : s.admitted = true := by
  unfold Site.Listed at ok
  unfold Site.admitted
  split
  next yes =>
    rw [yes] at ok
    exact any_member (x := s.property) ok (decide_eq_true rfl)
  next no =>
    rw [ite_eq_right no] at ok
    obtain ⟨m,mem,owner,name⟩ := ok
    exact any_member mem ((Bool.and_eq_true _ _).mpr ⟨decide_eq_true owner,decide_eq_true name⟩)

theorem prepared_safe {arg : Option Argument} {args : List V}
    (ok : Prepared strict r w arg args t) : safe arg = true := by
  cases ok with
  | call => rfl
  | apply ev => exact (valid_argument ev).1

theorem checked_iff : check p = true ↔ Verified strict p := by
  refine ⟨fun ok => verified ok strict,?_⟩
  intro good
  obtain ⟨_,_,_,_,_,_,_,_,arr,calls,_⟩ := TemporalBrand.realized good
  have valid := prepared_safe arr
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨⟨⟨admitted good.1,valid⟩,good.2.1⟩,(effects calls).2⟩

def File (strict : Bool) (p : TemporalBrand.Program) : Prop :=
  p.site.Listed ∧ p.receivers.isEmpty = false ∧
    ∀ (S : Type) (global : Object) (r : TemporalBrand.Realm) (w : World S),
      Live r p.site w → ∃ t, Executes strict global r p w t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨found,used,all⟩
    refine ⟨found,used,?_⟩
    intro S r w live
    obtain ⟨_,ran⟩ := all S {} r w live
    obtain ⟨_,_,_,first,second,_,trials,pres⟩ := sound live ran
    exact ⟨_,_,_,_,first,second,trials,pres⟩
  · intro ok
    have ready := checked_iff.mpr ok
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ready
    exact ⟨ok.1,ok.2.1,fun _ _ _ _ live => complete live ready.1.1.2 ready.2⟩

theorem check_iff : check p = true ↔ File strict p :=
  checked_iff.trans file_iff.symm

theorem realized (ok : File strict p) (global : Object) :
    ∃ t, Executes strict global (Example.layout p.site) p (Example.world p.site) t :=
  ok.2.2 _ global _ _ (Example.live _)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} :
    Pass strict effective ↔ TemporalBrand.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,check_iff.mp ok⟩

end JsProof.Test262.TemporalBrandComposition
