import FlowTemporalInfinityInstall

/-!
Choose the observed or direct value at run time. The monitored branch
retains the exact configured hook across argument evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

def sensor (r : TemporalInvalid.Realm) (sym : SymbolId) (k : Part) (sign : Sign)
    (w : World S) : Hook := NumberHook.configure w r.objectProto sym (ascii k.name) sign.number

theorem configured {q : Hook} (ready : NumberHook.Installed q w t)
    (tag : q.label = ascii k.name) (result : q.result = sign.number)
    (proto : q.proto = r.objectProto) (key : q.symbol = sym) :
    q = sensor r sym k sign w := by
  have got := ready.identifiers
  rw [tag,result,proto,key] at got
  exact got

def sample (r : TemporalInvalid.Realm) (sym : SymbolId) (k : Part) (sign : Sign) :
    Bool → Code S V
  | false => .done (.primitive (.number sign.number))
  | true =>
    .read fun w =>
      let q := sensor r sym k sign w
      seq (attach q) (.done (.object q.receiver))

theorem sample_iff : Runs sys (sample r sym k sign monitor) w v t ↔
    Probe r sym k sign w monitor v t := by
  constructor
  · intro ran
    cases monitor with
    | false => cases ran; exact .direct
    | true =>
      obtain ⟨_,installed,done⟩ := seq_iff.mp (Runs.read_iff.mp ran)
      cases done
      exact .object ((installed_iff rfl).mp installed) rfl rfl rfl rfl
  · intro ok
    cases ok with
    | direct => exact .done
    | object ready tag result proto key =>
      cases configured ready tag result proto key
      exact .read (seq_iff.mpr ⟨_,(installed_iff ready.identifiers).mpr ready,.done⟩)

theorem monitored (h : Probe r sym k sign w true v u) :
    v = .object (sensor r sym k sign w).receiver ∧
      NumberHook.Installed (sensor r sym k sign w) w u := by
  cases h with
  | object ready tag result proto key =>
    rw [← configured ready tag result proto key]
    exact ⟨rfl,ready⟩

theorem sample_state (h : Probe r sym k sign w monitor v u) :
    w.extendsHeap u ∧ u.symbol = w.symbol := by
  cases h with
  | direct => exact ⟨World.unchanged _,rfl⟩
  | object ready => exact ⟨ready.kept,by rw [ready.setup]; rfl⟩

end JsProof.Test262.TemporalInfinityComposition
