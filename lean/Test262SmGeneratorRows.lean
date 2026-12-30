import Test262SmGeneratorRowsRead
import Test262SmGeneratorRowsRelay

/-!
The proof relates both array iterators and generator relays to all four source assertions. The fourth assertion requires the completely rescanned direct eval argument. Neither a syntax error nor an exception satisfies that path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRows
open Objects
open Values (Text Number)
open GeneratorMeta (V num Store key)

def Both (rs : List Row) :=
  ∀ source, ∃ vs, Matrix source rs vs ∧
    ∀ h, Linked h rs vs → ∃ t, Yields (start h vs) vs t ∧ Unpacked t rs vs ∧ Preserves h t

theorem both {rs : List Row} (bounded : rs.length ≤ 16) : Both rs := by
  intro source
  obtain ⟨vs,rows⟩ := materialized (Nat.le_trans bounded (by decide)) source
  refine ⟨vs,rows,fun h linked => ?_⟩
  obtain ⟨t,steps,kept⟩ := yielded h vs
  exact ⟨t,steps,unpack (linked.keep kept),kept⟩

structure Bindings where
  foo : Option Nat := none
  bar : Option Nat := none
  baz : Option Nat := none

def assign (h : Bindings) (r : Row) : Bindings :=
  ⟨some r.a,some r.b,r.c <|> h.baz⟩

def locals (p : Program) :=
  (p.pairs ++ p.triples ++ p.pairs).foldl assign {}

-- Sloppy direct eval var declarations reuse the test function's bindings.
-- Strict eval has its own variable environment. In either case the global
-- assignment to actual survives leaving the eval environment.
structure Scope where
  outer : Bindings
  actual : Text

def evaluated (strict : Bool) (h : Bindings) (rs : List Row) : Scope :=
  let inner := rs.foldl assign (if strict then {} else h)
  ⟨if strict then h else inner,joined rs⟩

theorem direct (h : Bindings) (rs : List Row) :
    (evaluated true h rs).outer = h ∧
    (evaluated false h rs).outer = rs.foldl assign h ∧
    (evaluated true h rs).actual = (evaluated false h rs).actual :=
  ⟨rfl,rfl,rfl⟩

def Valid (triple : Bool) (rs : List Row) :=
  rs.length ≤ 16 ∧ valid triple rs = true

def comparison (summary output : Text) (c : Check) :=
  (c.expected,output,summary ++ c.suffix)

def agrees (args : Text × Text × Text) := args.1 = args.2.1

def Checked (three : Bool) (rs : List Row) (summary : Text) (c : Check) :=
  ∃ output, Prints three rs [] output ∧ agrees (comparison summary output c)

theorem checked_iff {three rs summary c} (ok : valid three rs = true) :
    Checked three rs summary c ↔ c.expected = joined rs := by
  constructor
  · rintro ⟨out,printed,eq⟩
    exact Eq.trans eq printed.result
  · intro eq; exact ⟨joined rs,prints ok [],eq⟩

def Runs (p : Program) :=
  Valid false p.pairs ∧ Valid true p.triples ∧
  Both p.pairs ∧ Both p.triples ∧
  Checked false p.pairs p.summary p.a ∧ Checked true p.triples p.summary p.b ∧
  Checked false p.pairs p.summary p.c ∧ decoded p.chunks = some () ∧
  AnnexConflict.Decoded (loop "iter2" true) p.chunks () ∧
  (∀ strict, Prints true p.triples [] (evaluated strict (locals p) p.triples).actual ∧
    agrees (comparison p.summary (evaluated strict (locals p) p.triples).actual p.d))

def approved (p : Program) :=
  decide (p.pairs.length ≤ 16) && valid false p.pairs &&
  decide (p.triples.length ≤ 16) && valid true p.triples &&
  Text.equal p.a.expected (joined p.pairs) &&
  Text.equal p.b.expected (joined p.triples) &&
  Text.equal p.c.expected (joined p.pairs) &&
  (decoded p.chunks).isSome &&
  Text.equal p.d.expected (joined p.triples)

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  unfold approved
  simp only [Bool.and_eq_true,decide_eq_true_eq,Text.equal_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨n,v⟩,m⟩,w⟩,a⟩,b⟩,c⟩,read⟩,d⟩
    have parsed : decoded p.chunks = some () := by
      cases e : decoded p.chunks with
      | none => rw [e] at read;cases read
      | some u => cases u;rfl
    exact ⟨⟨n,v⟩,⟨m,w⟩,both n,both m,(checked_iff v).mpr a,
      (checked_iff w).mpr b,(checked_iff v).mpr c,parsed,AnnexConflict.text_sound parsed,
      fun _ => ⟨prints w [],d⟩⟩
  · rintro ⟨⟨n,v⟩,⟨m,w⟩,_,_,a,b,c,read,_,d⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨n,v⟩,m⟩,w⟩,(checked_iff v).mp a⟩,(checked_iff w).mp b⟩,
      (checked_iff v).mp c⟩,by rw [read];rfl⟩,(d false).2⟩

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

end JsProof.Test262.SmGeneratorRows
