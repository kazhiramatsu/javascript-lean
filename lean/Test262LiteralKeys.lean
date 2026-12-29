import Test262LiteralKeysRead
import Test262LiteralKeysOrder

/-!
Complete Script source, mode, stateful evaluation and every requested observation. Non-strict yield identifiers remain unavailable to strict Scripts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)
def execute (strict : Bool) : Program → Option Result
  | .binding gen name own => binding strict gen name own
  | .resume gen outer sent absent own => viaYield strict gen outer sent absent own
  | .raised gen => raisedHere strict gen
  | .accessor name f s a b v want write last gen =>
    accessor strict name f s a b v want write last gen
  | .has a b v want write last => has strict a b v want write last
  | .expression a b c d x y z w => expression strict a b c d x y z w
  | .counter n count want slots => ordered strict n count want slots
  | .convert old newValue k expected => convertedKey strict old newValue k expected

def allowed (strict : Bool) (p : Program) := !(strict && looseOnly p)
def safe (r : Result) := r.heap.extra.valid && LiteralMethod.matchesAll r.probes

def run (strict : Bool) (p : Program) : Option Result := do
  guard (allowed strict p)
  let r ← execute strict p
  guard (safe r)
  pure r

def Runs (mode : Bool) (p : Program) (r : Result) : Prop :=
  allowed mode p = true ∧ execute mode p = some r ∧ r.heap.extra.valid = true ∧
    ∀ probe ∈ r.probes, Probe.Holds probe

theorem run_iff {mode p r} : run mode p = some r ↔ Runs mode p r := by
  constructor
  · intro ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨_,done,ok⟩ := unpack ok
    obtain ⟨_,yes,ok⟩ := unpack ok
    cases ok
    have obs := Bool.and_eq_true _ _ |>.mp (GeneratorMeta.guarded yes)
    exact ⟨GeneratorMeta.guarded valid,done,obs.1,LiteralMethod.every.mp obs.2⟩
  · rintro ⟨valid,done,checked,checks⟩
    have all := LiteralMethod.every.mpr checks
    exact repack (show guard (allowed mode p = true) = some () by rw [valid]; rfl)
      (repack done (repack (show guard (safe r = true) = some () by rw [safe,checked,all]; rfl) rfl))

def succeeds (strict : Bool) (p : Program) := (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def Effects (p : Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ last, Runs mode p last := by
  constructor
  · intro ok
    cases result : run mode p with
    | none => rw [succeeds,result] at ok; cases ok
    | some last => exact ⟨last,run_iff.mp result⟩
  · rintro ⟨last,ok⟩
    rw [succeeds,run_iff.mpr ok]; rfl

theorem check_iff (p : Program) : check p = true ↔ Effects p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩ mode
    cases mode
    · exact succeeds_iff.mp a
    · exact succeeds_iff.mp b
  · intro ok
    exact ⟨succeeds_iff.mpr (ok false),succeeds_iff.mpr (ok true)⟩

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds false p = true) : Pass false (script false raw) := by
  obtain ⟨last,run⟩ := succeeds_iff.mp ok
  exact ⟨ts,p,last,lexedWith lex bind comment tokens false,parsed,run⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true := by
  obtain ⟨ts,p,last,tokens,parsed,steps⟩ := ok
  exact ⟨ts,p,tokens,parsed,succeeds_iff.mpr ⟨last,steps⟩⟩



theorem strict_rejected {p} (sloppy : looseOnly p = true) : succeeds true p = false := by
  unfold succeeds run allowed
  rw [sloppy]
  rfl

theorem body_string {strict h old newValue name expected}
    (ok : Runs strict (.convert old newValue name expected) h) :
    ∃ id, ∃ u : Store, ∃ i t,
      install ((initial {shared := text old}).allocate fresh).2 id
        (ascii "toString") .ordinary strict (.coerce newValue name) = some u ∧
      property strict (u.allocate fresh).2 i (.object id) .shared = some (.normal (),t) ∧
      h.heap = (finish (publish t i) i false).2 ∧
      LiteralMethod.value h.heap i (key "p") = some (text expected) := by
  obtain ⟨id,u,i,t,v,registered,prop,last,seen,checks⟩ := converted_later (strict:=strict) (old:=old) (newValue:=newValue) (name:=name) (expected:=expected) (r:=h) ok.2.1
  have all := ok.2.2.2
  rw [checks] at all
  have eq : v = text expected := all _ (.head _)
  rw [eq] at seen
  exact ⟨id,u,i,t,registered,prop,last,seen⟩

end JsProof.Test262.LiteralKeys
