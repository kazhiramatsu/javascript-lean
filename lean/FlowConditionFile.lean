import FlowConditions
import FlowAdequacy

/-!
A sufficient and necessary family of obligations for every declaration
of a parsed Flow module. The expansion depth is chosen inside the
input quantifier. A fixed bound is optional. The predicates need no
decidability assumption on preconditions, results, heaps or receivers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Conditions

def start (fn : Decl) (h : Heap) (r : Val) (args : List Val) : World :=
  ⟨h,[Env.params fn.params args],r⟩

def code (m : Module) (fn : Decl) := Act.finishCall (execList m fn.body)

def target (c : Contract) (h : Heap) (r : Val) (args : List Val) : Post World Reply :=
  fun answer s => c.post h r args answer s.heap

def obligation (m : Module) (cs : Contracts) (fn : Decl) (c : Contract) : Prop :=
  ∀ h r args, c.pre h r args →
    ∃ depth, check (guarded m cs) depth (code m fn) (target c h r args) (start fn h r args)

def rows (m : Module) (cs : Contracts) : Module → Contracts → Prop
  | [], [] => True
  | fn :: rest, c :: more =>
    c.name = fn.name ∧ c.live m ∧ obligation m cs fn c ∧ rows m cs rest more
  | _, _ => False

def file (m : Module) (cs : Contracts) :=
  m ≠ [] ∧ (m.map Decl.name).Nodup ∧ rows m cs m cs

variable {m ds : Module} {cs specs : Contracts} {fn : Decl} {c : Contract} {source : String}

theorem body_iff : obligation m cs fn c ↔ Body m cs fn c := by
  exact ⟨fun proof h r args pre => Conditions.exact.mp (proof h r args pre),
    fun verified h r args pre => Conditions.exact.mpr (verified h r args pre)⟩

theorem rows_iff : rows m cs ds specs ↔ Checks m cs ds specs := by
  induction ds generalizing specs with
  | nil =>
    cases specs with
    | nil => exact ⟨fun _ => .nil,fun _ => trivial⟩
    | cons => exact ⟨fun h => False.elim h,fun h => by cases h⟩
  | cons fn rest ih =>
    cases specs with
    | nil => exact ⟨fun h => False.elim h,fun h => by cases h⟩
    | cons c more =>
      constructor
      · rintro ⟨name,live,goal,tail⟩
        exact .cons ⟨name,live,body_iff.mp goal⟩ (ih.mp tail)
      · intro verified
        cases verified with
        | cons sat tail => exact ⟨sat.named,sat.live,body_iff.mpr sat.body,ih.mpr tail⟩

theorem verified : file m cs ↔ Verified m cs :=
  ⟨fun h => ⟨h.1,h.2.1,rows_iff.mp h.2.2⟩,
   fun h => ⟨h.nonempty,h.distinct,rows_iff.mpr h.declarations⟩⟩

theorem module_iff (parsed : parse source = .ok m) :
    file m cs ↔ ModuleResult source m cs :=
  ⟨fun h => (verified.mp h).result parsed, fun result => verified.mpr result.verified⟩

theorem bounded (depth : Nat)
    (goal : ∀ h r args, c.pre h r args →
      check (guarded m cs) depth (code m fn) (target c h r args) (start fn h r args)) :
    obligation m cs fn c :=
  fun h r args pre => ⟨depth,goal h r args pre⟩

theorem with_summary {handler : Handler World Request Reply}
    (valid : Sound (guarded m cs) handler)
    (goal : ∀ h r args, c.pre h r args →
      fold handler (code m fn) (target c h r args) (start fn h r args)) :
    obligation m cs fn c :=
  body_iff.mpr (fun h r args pre => fold_sound valid (goal h r args pre))

/-- Replace an invocation by an established callee contract. Its postcondition
supplies the callee's heap. The saved lexical frames and receiver are restored. -/
theorem call {id : Nat} {s : World} {r : Val} {args : List Val} {post : Post World Reply}
    (sat : Satisfies m cs fn c) (found : Module.functionAt m id = some fn)
    (listed : contractAt cs id = some c) (pre : c.pre s.heap r args)
    (next : ∀ out t, c.post s.heap r args out t.heap →
      t.frames = s.frames → t.receiver = s.receiver → post out t) :
    defer (guarded m cs) (.invoke id r args) post s :=
  Contract.apply sat found listed pre next

end JsProof.Flow.Conditions
