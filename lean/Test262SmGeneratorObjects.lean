import Test262SmGeneratorObjectsRead

/-!
A generator's own prototype link supports instanceof independently of the receiver validation rules. The first scope never resumes either instance; the second rejects all invalid receivers before running the body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorObjects
open Objects
open Values (Text Number Datum)
open GeneratorMeta (V key num str flag)

def approved (p : Program) : Bool :=
  p.expect && Text.equal p.tagName (GeneratorMeta.ascii "[object Generator]") &&
    Nat.beq p.nextLen 1 && Nat.beq p.returnLen 1 && Nat.beq p.throwLen 1

def Length (n k i : Nat) (m : GeneratorMeta.Method) :=
  i = 1 ∧ Lookup (methods n k) m ∧
  Get noAccess (methods n k).heap m.id (key "length") (.object m.id) 12
    (.normal (num i),(methods n k).heap)

def Runs (p : Program) :=
  (defined base p.n).apply 14 none [] = some (.object 15,first p.n) ∧
  (first p.n).parent 15 = some (.object 13) ∧
  (first p.n).data 14 (key "prototype") = some (.object 13) ∧
  (first p.n).instanceTest (.object 15) 14 = some p.expect ∧
  rendered (first p.n) = some (.primitive (.text p.tagName)) ∧
  (first p.n).heap.node 15 = some {prototype := some 13} ∧
  (compared p.n).data 16 (key "length") = some (num 0) ∧
  (compared p.n).data 17 (key "length") = some (num 0) ∧
  (compared p.n).apply 14 none [] = some (.object 18,second p.n) ∧
  GeneratorMeta.strict (.object 18) (.object 15) = false ∧
  (defined (second p.n) p.k).apply 20 none [] = some (.object 21,methods p.n p.k) ∧
  Length p.n p.k p.nextLen .next ∧
  Length p.n p.k p.returnLen .leave ∧
  Length p.n p.k p.throwLen .raise ∧
  Matrix p.n p.k p.sample p.args

theorem length_one {n k i : Nat} {m} (e : i = 1) : Length n k i m := by
  subst i
  have r := (ready n k).1.2.1 m
  exact ⟨rfl,r,r.2.2.1⟩

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  obtain ⟨_,init,_,parent,proto,inst,_⟩ := started p.n
  have tag := (inherited_tag p.n).2.2.2.2.2
  unfold approved
  simp only [Bool.and_eq_true,Text.equal_iff,Nat.beq_eq]
  constructor
  · rintro ⟨⟨⟨⟨expect,display⟩,a⟩,b⟩,c⟩
    obtain ⟨empty,u,v,other,_,_,_,different⟩ := names_empty p.n
    refine ⟨init,parent,proto,?_,?_,empty,u,v,other,different,(methods_started p.n p.k).2.1,
      length_one a,length_one b,length_one c,rejected_all _ _ _ _⟩
    · rw [expect]; exact inst
    · rw [display]; exact tag
  · rintro ⟨_,_,_,ok,showed,_,_,_,_,_,_,a,b,c,_⟩
    rw [inst] at ok
    rw [tag] at showed
    exact ⟨⟨⟨⟨(Option.some.inj ok).symm,
      (Datum.text.inj (Objects.Value.primitive.inj (Option.some.inj showed))).symm⟩,a.1⟩,b.1⟩,c.1⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmGeneratorObjects
