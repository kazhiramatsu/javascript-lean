import Test262DescriptorReceiverScope

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorReceiver
open DescriptorScripts (Statement Action Store declared Sequence)
open DescriptorView (Term)

def put (ctx : Context) (x : String) (k v : Term) : Bool :=
  if named ctx .sink x then DescriptorView.key k && pureValue ctx v
  else if namespaceObject x then DescriptorView.key k && attributes ctx v
  else (prototype x || carrier ctx x) && DescriptorView.globalField k && attributeValue ctx v

def many (ctx : Context) : Term → Bool
  | .name x => namespaceObject x
  | .field .literal k v => DescriptorView.visible k && descriptor ctx v
  | _ => false

def allowed (ctx : Context) : Statement → Bool
  | .declare _ (some .literal) => true
  -- A stored { configurable: this } (or another Boolean field) has
  -- the same restricted use as the inline form. Keep its object identity.
  | .declare _ (some (.field .literal k (.name "#this"))) => truthField k
  | .declare _ (some (.instance allocator)) => projectedName allocator
  | .declare _ (some (.closure b)) => body ctx b
  | .declare _ (some v) | .check v => pureValue ctx v
  | .same _ left right => pureValue ctx left && pureValue ctx right
  | .enumerate _ x name flag =>
    named ctx .sink x && DescriptorView.visible name && named ctx .scalar flag
  | .act (.write (.name x) k v) => put ctx x k v
  | .act (.delete (.name x) k) => named ctx .sink x && DescriptorView.key k
  | .act (.evaluate (.apply (.define false) (.name x) k attrs)) =>
    named ctx .sink x && DescriptorView.key k && descriptor ctx attrs
  | .act (.evaluate (.apply .defineMany (.name x) attrs _)) =>
    named ctx .sink x && many ctx attrs
  | .verify (.name x) k expected _ =>
    named ctx .sink x && DescriptorView.key k && facts ctx expected
  | _ => false

def consumes : Statement → Bool
  | .act (.evaluate (.apply (.define _) ..))
  | .act (.evaluate (.apply .defineMany ..)) => true
  | _ => false

def safe (p : List Statement) : Bool :=
  let ctx := p.flatMap names
  unique (ctx.map Prod.fst) && p.all DescriptorView.disjoint &&
    p.any consumes && p.all (allowed ctx)

theorem guarded {p} (ok : safe p = true) :
    let ctx := p.flatMap names
    unique (ctx.map Prod.fst) = true ∧
    p.all DescriptorView.disjoint = true ∧
    p.any consumes = true ∧ p.all (allowed ctx) = true := by
  simp only [safe,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem hidden_write {ctx x k v}
    (carrierRef : named ctx .carrier x = true) (localName : namespaceObject x = false)
    (ok : put ctx x k v = true) : DescriptorView.globalField k = true := by
  have absent : named ctx .sink x = false := by
    unfold named at *
    rw [of_decide_eq_true carrierRef]
    rfl
  rw [put,absent,localName] at ok
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2

def initial (p : List Statement) : Store := p.foldl declared realm

def accepts (strict helper : Bool) (p : List Statement) :=
  (DescriptorScripts.run strict helper (initial p) p).isSome

def obligation (p : List Statement) := p.any DescriptorScripts.observes

def Completes (strict helper : Bool) (p : List Statement) :=
  safe p = true ∧ obligation p = true ∧ ∃ t, Sequence strict helper (initial p) p t

theorem accepts_iff {strict helper p} : accepts strict helper p = true ↔
    ∃ t, Sequence strict helper (initial p) p t := by
  unfold accepts
  constructor
  · intro yes
    cases hit : DescriptorScripts.run strict helper (initial p) p with
    | none => rw [hit] at yes;cases yes
    | some t => exact ⟨t,DescriptorScripts.run_iff.mp hit⟩
  · rintro ⟨t,ran⟩
    rw [DescriptorScripts.run_iff.mpr ran]
    rfl

end JsProof.Test262.DescriptorReceiver
