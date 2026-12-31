import PEqualBQP.Defs
namespace PEqualBQP.Outside.L_end_24.PB
open PEqualBQP.UniformLanguages Turing
open List (length_append length_cons length_replicate length_reverse flatMap_cons flatMap_nil singleton_append append_assoc append_nil cons_append)

-- Simulate the clocked transition on a shrinking window centered at the head.
namespace Head
abbrev Config(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
def pad{A:Type} (step:A→Option A) (a:A):A:=
 (step a).getD a
theorem some_run{A:Type}(step:A→Option A)(a b:A)(n:ℕ)
  (h:(flip bind step)^[n] (some a)=some b):(pad step)^[n] a=b:=by
 induction n generalizing b with
 | zero=>exact Option.some.inj h
 | succ n ih=>
  rw[Function.iterate_succ_apply'] at h ⊢
  cases he:(flip bind step)^[n] (some a) with
  | none=>
   rw[he] at h
   change (none:Option A)=some b at h
   cases h
  | some y=>
   rw[he] at h
   change step y=some b at h
   rw[ih y he]
   simp[pad,h]
theorem pad_run{A:Type}(step:A→Option A)(a b:A)(t:ℕ)
  (ht:StateTransition.EvalsToInTime step a (some b) t) (hb:step b=none):
  (pad step)^[t] a=b:=by
 have h:=some_run step a b ht.steps ht.evals_in_steps
 have fixed (k:ℕ):(pad step)^[k] b=b:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw[Function.iterate_succ_apply',ih]; simp[pad,hb]
 rw[←Nat.sub_add_cancel ht.steps_le_m,Function.iterate_add_apply,h,fixed]
variable {s:ℕ}
def start(s:ℕ) (x:Word):Config s:=TM0.init (x.map some)
theorem head_after(M:Machine s)(x:Word)(b:Bool)(t:ℕ)
  (hout:OutputsWithin M x [b] t):
  ((pad (TM0.step M))^[t] (start s x)).Tape.head=some b:=by
 obtain ⟨z,⟨ht⟩,hb,hz⟩:=hout
 rw[pad_run (TM0.step M) (start s x) z t ht hb]
 have hh:=congrArg ListBlank.head hz
 rw[Tape.right₀,ListBlank.head_cons] at hh
 exact hh
def nextQ(M:Machine s) (q:Fin (s+1)) (h:Option Bool):Fin (s+1):=
 match M q h with
 | none=>q
 | some (q',_)=>q'
def cell(M:Machine s)(q:Fin (s+1))(h:Option Bool)(center:Bool)
  (left mid right:Option Bool):Option Bool:=
 match M q h with
 | none=>mid
 | some (_,.move .left)=>left
 | some (_,.move .right)=>right
 | some (_,.write a)=>if center then a else mid
theorem stepQ(M:Machine s)(z:Config s):
  nextQ M z.q z.Tape.head=(pad (TM0.step M) z).q:=by
 rcases z with ⟨q,T⟩
 cases h:M q T.head with
 | none=>simp[nextQ,pad,TM0.step,h]
 | some p=>rcases p with ⟨q',a⟩; simp[nextQ,pad,TM0.step,h]
theorem stepCell(M:Machine s)(z:Config s)(i:ℤ):
  cell M z.q z.Tape.head (decide (i=0))
   (z.Tape.nth (i-1)) (z.Tape.nth i) (z.Tape.nth (i+1))=
    (pad (TM0.step M) z).Tape.nth i:=by
 rcases z with ⟨q,T⟩
 cases h:M q T.head with
 | none=>simp[cell,pad,TM0.step,h]
 | some p=>
  rcases p with ⟨q',a⟩
  cases a with
  | move d=>cases d <;> simp[cell,pad,TM0.step,h]
  | write a=>simp[cell,pad,TM0.step,h,Tape.write_nth]
abbrev Band(s r:ℕ):=Fin (s+1)×(Fin (2*r+1)→Option Bool)
def project(r:ℕ) (z:Config s):Band s r:=
 (z.q,fun j=>z.Tape.nth ((j.val:ℤ)-r))
def down(M:Machine s) (r:ℕ) (v:Band s (r+1)):Band s r:=
 let h:=v.2 ⟨r+1,by omega⟩
 (nextQ M v.1 h,fun j=>
  cell M v.1 h (decide (j.val=r))
   (v.2 ⟨j.val,by omega⟩)
   (v.2 ⟨j.val+1,by omega⟩)
   (v.2 ⟨j.val+2,by omega⟩))
theorem down_project(M:Machine s)(r:ℕ)(z:Config s):
  down M r (project (r+1) z)=project r (pad (TM0.step M) z):=by
 apply Prod.ext
 ·simp[down,project,stepQ]
 ·funext j
  have hc:decide (j.val=r)=decide ((j.val:ℤ)-r=0):=by
   simp[sub_eq_zero]
  have hl:(j.val:ℤ)-↑(r+1:ℕ)=(j.val:ℤ)-r-1:=by omega
  have hm:((j.val+1:ℕ):ℤ)-↑(r+1:ℕ)=(j.val:ℤ)-r:=by omega
  have hr:((j.val+2:ℕ):ℤ)-↑(r+1:ℕ)=(j.val:ℤ)-r+1:=by omega
  simp only[down,project,sub_self,Tape.nth_zero,hc,hl,hm,hr,stepCell]
def simulate(M:Machine s):(t:ℕ)→Band s t→Option Bool
 | 0,v=>v.2 0
 | r+1,v=>simulate M r (down M r v)
theorem simulate_project(M:Machine s)(r:ℕ)(z:Config s):
  simulate M r (project r z)=((pad (TM0.step M))^[r] z).Tape.head:=by
 induction r generalizing z with
 | zero=>simp[simulate,project]
 | succ r ih=>rw[simulate,down_project,ih,Function.iterate_succ_apply]
def load(s r:ℕ) (x:Word):Band s r:=
 (default,fun j=>if j.val<r then none else x[j.val-r]?)
theorem init_rel(s:ℕ)(x:Word)(i:ℤ):
  (start s x).Tape.nth i=if i<0 then none else x[i.toNat]?:=by
 cases i with
 | ofNat n=>
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (x.map some))).nth (n:ℤ)=_
  rw[Tape.mk'_nth_nat,ListBlank.nth_mk,List.getI_eq_getElem?_getD,List.getElem?_map]
  rw[ite_eq_right (not_lt.mpr (Int.natCast_nonneg n):¬Int.ofNat n<0)]
  change (x[n]?.map some).getD default=x[n]?
  cases x[n]? <;> rfl
 | negSucc n=>
  change (ListBlank.mk ([]:List (Option Bool))).nth n=_
  rw[ite_eq_left (by omega:Int.negSucc n<0),ListBlank.nth_mk,List.getI_nil]
  rfl
theorem load_project(s r:ℕ)(x:Word):
  load s r x=project r (start s x):=by
 apply Prod.ext
 ·rfl
 ·funext j
  dsimp only[load,project]
  rw[init_rel]
  have ht:((j.val:ℤ)-r).toNat=j.val-r:=by omega
  have hlt:((j.val:ℤ)-r<0)↔j.val<r:=by omega
  simp only[ht,hlt]
theorem simulate_correct(M:Machine s)(x:Word)(b:Bool)(t:ℕ)
  (h:OutputsWithin M x [b] t):simulate M t (load s t x)=some b:=by
 rw[load_project,simulate_project,head_after M x b t h]
abbrev Wiring(n G:ℕ):=
 (i:Fin G)→Fin (n+1+i.val)×Fin (n+1+i.val)
variable {n G:ℕ}
def wireGate(p:Wiring n G)(i:Fin G):Nand (n+(G+1)) where
 a:=⟨(p i).1.val,by omega⟩
 b:=⟨(p i).2.val,by omega⟩
 dst:=⟨n+1+i.val,by omega⟩
 a_ne:=by
  intro e
  have h:=congrArg Fin.val e
  change (p i).1.val=n+1+i.val at h
  omega
 b_ne:=by
  intro e
  have h:=congrArg Fin.val e
  change (p i).2.val=n+1+i.val at h
  omega
def assemble(p:Wiring n G):Program Nand n:=
 ⟨G+1,⟨n+G,by omega⟩,List.ofFn (wireGate p)⟩
theorem assemble_length(p:Wiring n G):(assemble p).gates.length=G:=
 List.length_ofFn
theorem assemble_fresh(p:Wiring n G):Fresh (assemble p):=by
 unfold Fresh
 dsimp only[assemble]
 constructor
 ·intro g hg
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hg
  change n≤n+1+i.val
  omega
 ·rw[List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw[List.getElem_ofFn,List.getElem_ofFn]
  intro e
  have h:=congrArg Fin.val e
  change n+1+i=n+1+j at h
  omega
end Head
open PEqualBQP
namespace Head
variable {n G:ℕ}
def GateEqs(p:Wiring n G) (w:Bits (n+(G+1))):Prop:=
 ∀i:Fin G,w (wireGate p i).dst=(wireGate p i).value w
theorem prefix_correct(p:Wiring n G)(u w:Bits (n+(G+1)))
  (hstart:∀q:Fin (n+(G+1)),q.val≤n→u q=w q)
  (heq:GateEqs p w) (k:ℕ) (hk:k≤G):
  ∀q:Fin (n+(G+1)),q.val<n+1+k→
   runNand ((List.ofFn (wireGate p)).take k) u q=w q:=by
 induction k with
 | zero=>
  intro q hq
  simpa only[List.take_zero,runNand,List.foldl_nil] using hstart q (by omega)
 | succ k ih=>
  intro q hq
  have hkg:k<G:=hk
  have hl:k<(List.ofFn (wireGate p)).length:=by
   rw[List.length_ofFn]
   exact hkg
  rw[List.take_succ_eq_append_getElem hl,List.getElem_ofFn]
  let i:Fin G:=⟨k,hkg⟩
  let g:=wireGate p i
  let v:=runNand ((List.ofFn (wireGate p)).take k) u
  unfold runNand
  rw[List.foldl_append]
  change g.write v q=w q
  by_cases e:q=g.dst
  ·subst q
   have ha:v g.a=w g.a:=ih (by omega) g.a (p i).1.isLt
   have hb:v g.b=w g.b:=ih (by omega) g.b (p i).2.isLt
   have hw:w g.dst=g.value w:=heq i
   rw[Nand.write,Function.update_self,hw]
   simp only[Nand.value,ha,hb]
  ·rw[Nand.write,Function.update_of_ne e]
   have ne:q.val≠n+1+k:=fun h=>e (Fin.ext h)
   exact ih (by omega) q (by omega)
theorem assemble_run(p:Wiring n G)(u w:Bits (n+(G+1)))
  (hstart:∀q:Fin (n+(G+1)),q.val≤n→u q=w q)
  (heq:GateEqs p w):
  runNand (assemble p).gates u=w:=by
 funext q
 have h:=prefix_correct p u w hstart heq G (le_refl _) q (by omega)
 rw[List.take_of_length_le (by rw[List.length_ofFn])] at h
 exact h
theorem assemble_run_input(x:Word)(p:Wiring x.length G)
  (w:Bits (x.length+(G+1)))
  (hin:∀j:Fin x.length,w ⟨j.val,by omega⟩=if x[j.val] then 1 else 0)
  (hz:w ⟨x.length,by omega⟩=0)
  (heq:GateEqs p w):
  runNand (assemble p).gates (initial x (G+1))=w:=by
 refine assemble_run p _ _ ?_ heq
 intro q hq
 rcases lt_or_eq_of_le hq with h | h
 ·unfold initial
  rw[dite_eq_left h]
  exact (hin ⟨q.val,h⟩).symm
 ·have e:q=⟨x.length,by omega⟩:=Fin.ext h
  rw[e,hz]
  simp[initial]
end Head

-- Each finite truth table is a NAND formula with a fixed set of ports.
namespace Lut
open PEqualBQP
inductive ExprB(I:Type) where
 | zero
 | key (i:I)
 | nand (a b:ExprB I)
namespace ExprB
variable {I:Type}
def eval(x:I→Fin 2):ExprB I→Fin 2
 | .zero=>0
 | .key i=>x i
 | .nand a b=>1-eval x a*eval x b
def inv(a:ExprB I):=nand a a
end ExprB
end Lut
namespace Lut
open PEqualBQP
abbrev Code:=List (ℕ×ℕ)
def Holds(p:ℕ→ℕ×ℕ→Prop)(b:ℕ):Code→Prop
 | []=>True
 | g::gs=>p b g∧Holds p (b+1) gs
theorem holdsCat(p:ℕ→ℕ×ℕ→Prop)(b:ℕ)(u v:Code):
  Holds p b (u++v)↔Holds p b u∧Holds p (b+u.length) v:=by
 induction u generalizing b with
 | nil=>simp[Holds]
 | cons a u ih=>
  simp only[cons_append,Holds,ih,length_cons,and_assoc]
  rw[show b+1+u.length=b+(u.length+1) by omega]
theorem holdsIx{p:ℕ→ℕ×ℕ→Prop}{b:ℕ}{gs:Code}(h:Holds p b gs)
  (i:ℕ) (hi:i<gs.length):p (b+i) gs[i]:=by
 induction gs generalizing i b with
 | nil=>simp at hi
 | cons g gs ih=>
  cases i with
  | zero=>exact h.1
  | succ i=>
   rw[List.getElem_cons_succ,show b+i.succ=b+1+i by omega]
   exact ih h.2 i (by simpa using hi)
def Prior(b:ℕ) (g:ℕ×ℕ):=g.1<b∧g.2<b
def SatB(v:ℕ→Fin 2) (b:ℕ) (g:ℕ×ℕ):=
 v b=1-v g.1*v g.2
namespace ExprB
variable {I:Type}
def cost:ExprB I→ℕ
 | .zero | .key _=>0
 | .nand a b=>cost a+cost b+1
def output(r:I→ℕ)(z start:ℕ):ExprB I→ℕ
 | .zero=>z
 | .key i=>r i
 | .nand a b=>start+cost a+cost b
def emit(r:I→ℕ)(z start:ℕ):ExprB I→Code
 | .zero | .key _=>[]
 | .nand a b=>emit r z start a++emit r z (start+cost a) b++
   [(output r z start a,output r z (start+cost a) b)]
variable (r:I→ℕ)(z start:ℕ)
@[simp] theorem emit_length (t:ExprB I):
  (emit r z start t).length=cost t:=by
 induction t generalizing start <;> simp[emit,cost,Nat.add_assoc, *]
theorem output_lt(t:ExprB I)(hz:z<start)(hr:∀i,r i<start):
  output r z start t<start+cost t:=by
 cases t with
 | zero=>exact hz
 | key i=>exact hr i
 | nand a b=>simp only[output,cost]; omega
theorem emit_before(t:ExprB I)(hz:z<start)(hr:∀i,r i<start):
  Holds Prior start (emit r z start t):=by
 induction t generalizing start with
 | zero | key=>exact True.intro
 | nand a b ha hb=>
  have hz':z<start+cost a:=by omega
  have hr':∀i,r i<start+cost a:=fun i=>by have:=hr i; omega
  rw[emit,holdsCat,holdsCat,length_append,emit_length,emit_length]
  refine ⟨⟨ha start hz hr,hb _ hz' hr'⟩,⟨⟨?_,?_⟩,trivial⟩⟩
  ·have:=output_lt r z start a hz hr
   omega
  ·have:=output_lt r z (start+cost a) b hz' hr'
   omega
theorem emit_value(t:ExprB I)(v:ℕ→Fin 2)(hz:v z=0)
  (h:Holds (SatB v) start (emit r z start t)):
  v (output r z start t)=eval (v∘r) t:=by
 induction t generalizing start with
 | zero=>exact hz
 | key=>rfl
 | nand a b ha hb=>
  rw[emit,holdsCat,holdsCat,length_append,emit_length,emit_length] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩:=h
  have last:=h₃.1
  simp only[SatB,←Nat.add_assoc,ha start h₁,hb (start+cost a) h₂] at last
  exact last
def block(t:ExprB I):Code:=
 let q:=output r z start t
 let j:=start+cost t
 emit r z start t++[(q,q),(j,j)]
@[simp] theorem block_length (t:ExprB I):
  (block r z start t).length=cost t+2:=by simp[block]
theorem block_before(t:ExprB I)(hz:z<start)(hr:∀i,r i<start):
  Holds Prior start (block r z start t):=by
 unfold block
 rw[holdsCat,emit_length]
 have h:=output_lt r z start t hz hr
 exact ⟨emit_before r z start t hz hr,⟨h,h⟩,⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩,trivial⟩
theorem block_value(t:ExprB I)(v:ℕ→Fin 2)(hz:v z=0)
  (h:Holds (SatB v) start (block r z start t)):
  v (start+cost t+1)=eval (v∘r) t:=by
 unfold block at h
 rw[holdsCat,emit_length] at h
 have h₁:=h.2.1
 have h₂:=h.2.2.1
 simp only[SatB] at h₁ h₂
 rw[h₂,h₁,emit_value r z start t v hz h.1]
 exact (by decide:∀a:Fin 2,1-(1-a*a)*(1-a*a)=a) _
end ExprB
end Lut
namespace Lut.ExprB
variable {I:Type}
def mux(i:I) (yes no:ExprB I):ExprB I:=
 nand (nand (key i) yes) (nand (inv (key i)) no)
theorem eval_mux(x:I→Fin 2)(i:I)(yes no:ExprB I):
  eval x (mux i yes no)=if x i=1 then eval x yes else eval x no:=by
 have h:∀a y n:Fin 2,
   1-(1-a*y)*(1-(1-a*a)*n)=if a=1 then y else n:=by decide
 exact h _ _ _
def build [DecidableEq I] (f:(I→Fin 2)→Fin 2)(a:I→Fin 2):
  List I→ExprB I
 | []=>if f a=1 then inv zero else zero
 | i::is=>mux i (build f (Function.update a i 1) is)
           (build f (Function.update a i 0) is)
theorem build_ok [DecidableEq I] (f:(I→Fin 2)→Fin 2)(a x:I→Fin 2)(is:List I)
  (h:∀j,j ∉ is→a j=x j):eval x (build f a is)=f x:=by
 induction is generalizing a with
 | nil=>
  have he:a=x:=funext fun j=>h j (by simp)
  subst a
  rw[build]
  split
  ·rename_i e
   rw[e]
   rfl
  ·rename_i e
   exact (by decide:∀b:Fin 2,b≠1→0=b) _ e
 | cons i is ih=>
  have good:eval x (build f (Function.update a i (x i)) is)=f x:=by
   apply ih
   intro j hj
   by_cases e:j=i
   ·subst j
    exact Function.update_self _ _ _
   ·rw[Function.update_of_ne e]
    exact h j (by simp[e,hj])
  rw[build,eval_mux]
  split
  ·rename_i e
   rw[e] at good
   exact good
  ·rename_i e
   have e0:=(by decide:∀b:Fin 2,b≠1→b=0) _ e
   rw[e0] at good
   exact good
end Lut.ExprB
namespace BitsIn
open Head Lut
variable {s r:ℕ}
def bit(x:Bool):Fin 2:=if x then 1 else 0
def symbol(h:Option Bool) (b:Bool):Fin 2:=
 if b then bit (h.getD false) else bit h.isSome
def sRead(x:Bool→Fin 2):Option Bool:=
 if x false=1 then some (decide (x true=1)) else none
theorem read_symbol(h:Option Bool):sRead (symbol h)=h:=by
 cases h with
 | none=>rfl
 | some b=>cases b <;> rfl
def oneHot(q i:Fin (s+1)):Fin 2:=if i=q then 1 else 0
def readQ(x:Fin (s+1)→Fin 2):Fin (s+1):=
 ∑ i,if x i=1 then i else 0
theorem read_q(q:Fin (s+1)):readQ (oneHot q)=q:=by
 simp[readQ,oneHot]
abbrev Ctrl(s:ℕ):=Fin (s+1) ⊕ Bool
abbrev Cell(s:ℕ):=Ctrl s ⊕ (Unit ⊕ (Fin 3×Bool))
def ctrlInput(q:Fin (s+1)) (h:Option Bool):Ctrl s→Fin 2:=
 Sum.elim (oneHot q) (symbol h)
def cellInput(q:Fin (s+1))(h:Option Bool)(center:Bool)
  (nearby:Fin 3→Option Bool):Cell s→Fin 2:=
 Sum.elim (ctrlInput q h)
  (Sum.elim (fun _=>bit center) (fun p=>symbol (nearby p.1) p.2))
def ctrlTable(M:Machine s) (i:Fin (s+1)) (x:Ctrl s→Fin 2):Fin 2:=
 oneHot (nextQ M (readQ (fun j=>x (.inl j))) (sRead (fun b=>x (.inr b)))) i
def cellTable(M:Machine s) (b:Bool) (x:Cell s→Fin 2):Fin 2:=
 let q:=readQ (fun j=>x (.inl (.inl j)))
 let h:=sRead (fun k=>x (.inl (.inr k)))
 let center:=decide (x (.inr (.inl ()))=1)
 let read (d:Fin 3):=sRead (fun k=>x (.inr (.inr (d,k))))
 symbol (cell M q h center (read 0) (read 1) (read 2)) b
def controls(s:ℕ):List (Ctrl s):=
 (List.finRange (s+1)).map Sum.inl++[.inr false,.inr true]
def cells(s:ℕ):List (Cell s):=
 (controls s).map Sum.inl++[.inr (.inl ())]++
  (List.finRange 3).flatMap (fun i=>[.inr (.inr (i,false)),.inr (.inr (i,true))])
theorem controls_all(s:ℕ) (i:Ctrl s):i∈controls s:=by
 rcases i with i | (_ | _) <;> simp[controls]
theorem cells_all(s:ℕ) (i:Cell s):i∈cells s:=by
 rcases i with i | u | ⟨j,b⟩
 ·exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (controls_all s i)))
 ·cases u
  simp[cells]
 ·cases b <;> simp[cells]
def cForm(M:Machine s) (i:Fin (s+1)):ExprB (Ctrl s):=
 ExprB.build (ctrlTable M i) (fun _=>0) (controls s)
def sForm(M:Machine s) (b:Bool):ExprB (Cell s):=
 ExprB.build (cellTable M b) (fun _=>0) (cells s)
theorem ctrl_eval(M:Machine s)(i:Fin (s+1))(x:Ctrl s→Fin 2):
  ExprB.eval x (cForm M i)=ctrlTable M i x:=
 ExprB.build_ok _ _ _ _ (fun j h=>False.elim (h (controls_all s j)))
theorem cell_eval(M:Machine s)(b:Bool)(x:Cell s→Fin 2):
  ExprB.eval x (sForm M b)=cellTable M b x:=
 ExprB.build_ok _ _ _ _ (fun j h=>False.elim (h (cells_all s j)))
theorem ctrl_correct(M:Machine s)(i q:Fin (s+1))(h:Option Bool):
  ExprB.eval (ctrlInput q h) (cForm M i)=oneHot (nextQ M q h) i:=by
 rw[ctrl_eval]
 change oneHot (nextQ M (readQ (oneHot q)) (sRead (symbol h))) i=_
 rw[read_q,read_symbol]
theorem cell_correct(M:Machine s)(b:Bool)(q:Fin (s+1))(h:Option Bool)
  (center:Bool) (nearby:Fin 3→Option Bool):
  ExprB.eval (cellInput q h center nearby) (sForm M b)=
   symbol (cell M q h center (nearby 0) (nearby 1) (nearby 2)) b:=by
 rw[cell_eval]
 change symbol (cell M (readQ (oneHot q)) (sRead (symbol h)) (decide (bit center=1))
  (sRead (symbol (nearby 0))) (sRead (symbol (nearby 1)))
  (sRead (symbol (nearby 2)))) b=_
 have hc:decide (bit center=1)=center:=by cases center <;> rfl
 rw[read_q,read_symbol,hc,read_symbol,read_symbol,read_symbol]
abbrev KeyW(s r:ℕ):=Fin (s+1) ⊕ (Fin (2*r+1)×Bool)
abbrev Signals(s r:ℕ):=KeyW s r→Fin 2
abbrev Source(I:Type):=Bool ⊕ I
def readSrc{I:Type} (x:I→Fin 2):Source I→Fin 2:=Sum.elim bit x
def encode(v:Band s r):Signals s r:=
 Sum.elim (oneHot v.1) (fun p=>symbol (v.2 p.1) p.2)
def cWire(r:ℕ):Ctrl s→KeyW s (r+1)
 | .inl i=>.inl i
 | .inr b=>.inr (⟨r+1,by omega⟩,b)
def sWire(r:ℕ)(j:Fin (2*r+1)):Cell s→Source (KeyW s (r+1))
 | .inl i=>.inr (cWire r i)
 | .inr (.inl _)=>.inl (decide (j.val=r))
 | .inr (.inr (d,b))=>.inr (.inr (⟨j.val+d.val,by omega⟩,b))
theorem ctrl_ports(v:Band s (r+1)):
  (encode v∘cWire r)=ctrlInput v.1 (v.2 ⟨r+1,by omega⟩):=by
 funext p
 cases p <;> rfl
theorem cell_ports(v:Band s (r+1))(j:Fin (2*r+1)):
  (readSrc (encode v)∘sWire r j)=
   cellInput v.1 (v.2 ⟨r+1,by omega⟩) (decide (j.val=r))
    (fun d=>v.2 ⟨j.val+d.val,by omega⟩):=by
 funext p
 rcases p with (i | b) | u | ⟨d,b⟩ <;> rfl
def layer(M:Machine s)(r:ℕ)(x:Signals s (r+1)):
  Signals s r
 | .inl i=>ExprB.eval (x∘cWire r) (cForm M i)
 | .inr (j,b)=>ExprB.eval (readSrc x∘sWire r j) (sForm M b)
theorem layer_correct(M:Machine s)(r:ℕ)(v:Band s (r+1)):
  layer M r (encode v)=encode (down M r v):=by
 funext p
 rcases p with i | ⟨j,b⟩
 ·rw[layer,ctrl_ports,ctrl_correct]
  rfl
 ·rw[layer,cell_ports,cell_correct]
  rfl
def inWire(s r n:ℕ):KeyW s r→Source (Fin n)
 | .inl i=>.inl (decide (i=0))
 | .inr (j,b)=>
  if j.val<r then .inl false
  else if h:j.val-r<n then
   if b then .inr ⟨j.val-r,h⟩ else .inl true
  else .inl false
def inBits(x:Word):Fin x.length→Fin 2:=fun i=>bit (x.get i)
theorem load_correct(s r:ℕ)(x:Word):
  (readSrc (inBits x)∘inWire s r x.length)=encode (load s r x):=by
 funext p
 rcases p with i | ⟨j,b⟩
 ·change bit (decide (i=0))=oneHot (0:Fin (s+1)) i
  simp[bit,oneHot]
 ·change readSrc (inBits x) (inWire s r x.length (.inr (j,b)))=
   symbol (if j.val<r then none else x[j.val-r]?) b
  by_cases left:j.val<r
  ·rw[inWire,ite_eq_left left,ite_eq_left left]
   cases b <;> rfl
  ·rw[inWire,ite_eq_right left,ite_eq_right left]
   by_cases inside:j.val-r<x.length
   ·rw[dite_eq_left inside,List.getElem?_eq_getElem inside]
    cases b <;> rfl
   ·rw[dite_eq_right inside,List.getElem?_eq_none (Nat.le_of_not_gt inside)]
    cases b <;> rfl
def runBits(M:Machine s):(r:ℕ)→Signals s r→Fin 2
 | 0,x=>x (.inr (0,true))
 | r+1,x=>runBits M r (layer M r x)
theorem run_correct(M:Machine s)(r:ℕ)(v:Band s r):
  runBits M r (encode v)=symbol (simulate M r v) true:=by
 induction r with
 | zero=>rfl
 | succ r ih=>rw[runBits,layer_correct,ih,simulate]
def outBit(M:Machine s) (t n:ℕ) (x:Fin n→Fin 2):Fin 2:=
 runBits M t (readSrc x∘inWire s t n)
theorem circuitBit_decides(M:Machine s)(t:ℕ)(x:Word)(b:Bool)
  (h:OutputsWithin M x [b] t):outBit M t x.length (inBits x)=bit b:=by
 rw[outBit,load_correct,run_correct,simulate_correct M x b t h]
 rfl
end BitsIn
namespace Net
open BitsIn Lut
def pins{I:Type} (z:ℕ) (r:I→ℕ):Source I→ℕ:=
 Sum.elim (fun b=>if b then z+1 else z) r
theorem pins_eval{I:Type}(z:ℕ)(r:I→ℕ)(v:ℕ→Fin 2)
  (hz:v z=0) (ho:v (z+1)=1):v∘pins z r=readSrc (v∘r):=by
 funext p
 rcases p with (_ | _) | i
 ·exact hz
 ·exact ho
 ·rfl
theorem pins_before{I:Type}{z start:ℕ}{r:I→ℕ}
  (hz:z+1<start) (hr:∀i,r i<start):∀p:Source I,pins z r p<start:=by
 rintro ((_ | _) | i)
 ·exact Nat.lt_trans (Nat.lt_succ_self z) hz
 ·exact hz
 ·exact hr i
end Net
namespace Lut
open PEqualBQP Head
def toWiring{n:ℕ}(code:Code)(h:Holds Prior (n+1) code):
  Wiring n code.length:=
 fun i=>
  (⟨code[i.val].1,(holdsIx h i.val i.isLt).1⟩,
   ⟨code[i.val].2,(holdsIx h i.val i.isLt).2⟩)
theorem extend{b:ℕ}{code:Code}(h:Holds Prior b code)(u:ℕ→Fin 2):
  ∃v:ℕ→Fin 2,(∀j,j<b→v j=u j)∧Holds (SatB v) b code:=by
 induction code generalizing b u with
 | nil=>exact ⟨u,fun _ _=>rfl,trivial⟩
 | cons g gs ih=>
  let w:=Function.update u b (1-u g.1*u g.2)
  obtain ⟨v,hv,ht⟩:=ih h.2 w
  have hvu (j:ℕ) (hj:j<b):v j=u j:=by
   rw[hv j (by omega)]
   exact Function.update_of_ne (Nat.ne_of_lt hj) _ _
  refine ⟨v,hvu,?_,ht⟩
  unfold SatB
  rw[hvu g.1 h.1.1,hvu g.2 h.1.2,hv b (by omega)]
  exact Function.update_self _ _ _
theorem toWiring_equations{n:ℕ}{code:Code}(h:Holds Prior (n+1) code)
  {v:ℕ→Fin 2} (hv:Holds (SatB v) (n+1) code):
  GateEqs (toWiring code h) (fun j=>v j.val):=by
 intro i
 exact holdsIx hv i.val i.isLt
theorem code_run(x:Word){code:Code}(h:Holds Prior (x.length+1) code)
  (v:ℕ→Fin 2)
  (hin:∀j:Fin x.length,v j.val=if x[j.val] then 1 else 0)
  (hz:v x.length=0) (hv:Holds (SatB v) (x.length+1) code):
  runNand (assemble (toWiring code h)).gates (initial x (code.length+1))=
   (fun i=>v i.val):=
 assemble_run_input x (toWiring code h) _ hin hz (toWiring_equations h hv)
theorem realize(x:Word)(code:Code)(h:Holds Prior (x.length+1) code):
  ∃v:ℕ→Fin 2,
   (∀j:Fin x.length,v j.val=if x[j.val] then 1 else 0)∧
   v x.length=0∧
   Holds (SatB v) (x.length+1) code∧
   runNand (assemble (toWiring code h)).gates (initial x (code.length+1))
    (assemble (toWiring code h)).output=v (x.length+code.length):=by
 let u:ℕ→Fin 2:=fun i=>if h:i<x.length then (if x[i] then 1 else 0) else 0
 obtain ⟨v,hp,hv⟩:=extend h u
 have hin (j:Fin x.length):v j.val=if x[j.val] then 1 else 0:=by
  rw[hp _ (by omega)]
  simp only[u,dite_eq_left j.isLt]
 have hz:v x.length=0:=by
  rw[hp _ (by omega)]
  simp[u]
 refine ⟨v,hin,hz,hv,?_⟩
 rw[code_run x h v hin hz hv]
 rfl
end Lut
namespace SizeBd
abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
def clearFrom(T:Tape (Option Bool)) (n:ℕ):Prop:=
 ∀i:ℕ,n≤ i→T.nth (i:ℤ)=none
theorem advance{s:ℕ}(M:Machine s)(u v:Cfg s)(n:ℕ)
  (h:TM0.step M u=some v) (hc:clearFrom u.Tape n):
  clearFrom v.Tape (n+1):=by
 simp only[TM0.step,Option.map_eq_some_iff] at h
 rcases h with ⟨⟨r,act⟩,hm,rfl⟩
 intro i hi
 cases act with
 | write a=>
  change (u.Tape.write a).nth (i:ℤ)=none
  rw[Tape.write_nth,ite_eq_right (by omega)]
  exact hc i (by omega)
 | move d=>
  change (u.Tape.move d).nth (i:ℤ)=none
  cases d with
  | left=>
   rw[Tape.move_left_nth,show (i:ℤ)-1=((i-1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
  | right=>
   rw[Tape.move_right_nth,show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
theorem emptyArea{s:ℕ}(M:Machine s)(w:Word)(k:ℕ)(z:Cfg s)
  (h:(tick M)^[k] (some (TM0.init (w.map some)))=some z):
  clearFrom z.Tape (w.length+k):=by
 induction k generalizing z with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at h
  subst z
  intro i hi
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i:ℤ)=none
  rw[Tape.mk'_nth_nat,ListBlank.nth_mk]
  exact List.getI_eq_default _ (by simpa using hi)
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at h
  cases ht:(tick M)^[k] (some (TM0.init (w.map some))) with
  | none=>
   rw[ht] at h
   change (none:Option (Cfg s))=some z at h
   cases h
  | some u=>
   rw[ht] at h
   exact advance M u z (w.length+k) h (ih u ht)
theorem output_bound{s:ℕ}(M:Machine s)(w v:Word)(t:ℕ)
  (h:OutputsWithin M w v t):v.length≤w.length+t:=by
 rcases h with ⟨z,⟨⟨⟨k,he⟩,hle⟩⟩,_,hr⟩
 change k≤t at hle
 by_contra! hgt
 have hm:w.length+t<(v.map some).length:=by simpa using hgt
 have hb:=emptyArea M w k z he (w.length+t) (by omega)
 rw[←Tape.right₀_nth,hr,ListBlank.nth_mk,List.getI_eq_getElem _ hm,
   List.getElem_map] at hb
 cases hb
theorem header{G:ℕ→Type}{n:ℕ}(C:Program G n)(encode:∀{w},G w→Word):
  C.ancillas+C.gates.length+C.output.val+3≤(C.code encode).length:=by
 simp only[Program.code,field,length_append,length_replicate,
  length_cons,List.length_nil]
 omega
theorem clock_size{G:ℕ→Type}{s n c k:ℕ}(M:Machine s)(C:Program G n)
  (encode:∀{w},G w→Word)
  (h:OutputsWithin M (List.replicate n true) (C.code encode) (c*(n+1)^k)):
  n+C.ancillas+C.gates.length≤(c+2)*(n+1)^(max 1 k):=by
 have hcode:=header C encode
 have hlen:=output_bound M _ _ _ h
 rw[length_replicate] at hlen
 have hp:0<n+1:=Nat.succ_pos _
 have h1:n+1≤(n+1)^(max 1 k):=by
  simpa only[pow_one] using (Nat.pow_le_pow_right hp (le_max_left 1 k))
 have hk:=Nat.mul_le_mul_left c (Nat.pow_le_pow_right hp (le_max_right 1 k))
 rw[Nat.add_mul]
 omega
theorem uniform_polySize{G:ℕ→Type}(F:∀n,Program G n)
  (encode:∀{w},G w→Word) (h:Uniform F encode):PolySize F:=by
 obtain ⟨s,M,c,k,run⟩:=h
 refine ⟨c+2,max 1 k,fun n=>?_⟩
 apply clock_size M (F n) encode
 simpa only[length_replicate] using run n
end SizeBd
namespace Net
open Lut Head BitsIn
def gateW(b:ℕ) (g:ℕ×ℕ):Word:=
 field 0++field g.1++field g.2++field b
def stream(b:ℕ):Code→Word
 | []=>[]
 | g::gs=>gateW b g++stream (b+1) gs
theorem streamCat(b:ℕ)(u v:Code):
  stream b (u++v)=stream b u++stream (b+u.length) v:=by
 induction u generalizing b with
 | nil=>simp[stream]
 | cons g gs ih=>
  simp only[cons_append,stream,ih,length_cons,append_assoc]
  rw[show b+1+gs.length=b+(gs.length+1) by omega]
theorem stream_ofFn(b:ℕ)(gs:Code):
  stream b gs=
   (List.ofFn (fun i:Fin gs.length=>gateW (b+i.val) gs[i.val])).flatten:=by
 induction gs generalizing b with
 | nil=>rfl
 | cons g gs ih=>
  have shift (i:ℕ):b+1+i=b+(i+1):=by omega
  simp only[stream,ih,length_cons,List.ofFn_succ,List.flatten_cons,
   Fin.val_zero,Nat.add_zero,List.getElem_cons_zero,Fin.val_succ,
   List.getElem_cons_succ,shift]
def serial(n:ℕ) (gs:Code):Word:=
 field (gs.length+1)++field (n+gs.length)++field gs.length++stream (n+1) gs
theorem serial_eq(n:ℕ)(gs:Code)(h:Holds Prior (n+1) gs):
  serial n gs=(assemble (toWiring gs h)).code Nand.code:=by
 rw[serial,stream_ofFn,Program.code,assemble_length]
 simp only[assemble,List.flatMap_def,List.map_ofFn]
 rfl
variable {s:ℕ}
def Spec(M:Machine s) (t n:ℕ) (gs:Code):Prop:=
 Holds Prior (n+1) gs∧∀v:ℕ→Fin 2,v n=0→
  Holds (SatB v) (n+1) gs→
  v (n+gs.length)=outBit M t n (v∘Fin.val)
def UW(M:Machine s) (c k:ℕ):Prop:=
 ∃gs:ℕ→Code,
  (∀n,Spec M (c*(n+1)^k) n (gs n))∧
  PolyTransduces (fun n=>List.replicate n true) (fun n=>serial n (gs n))
def UC:Prop:=
 ∀(s:ℕ) (M:Machine s) (c k:ℕ),UW M c k
theorem from_witness(M:Machine s)(c k:ℕ)(h:UW M c k):
  ∃F:∀n,Program Nand n,Uniform F Nand.code∧PolySize F∧
   (∀n,Fresh (F n))∧
   ∀x:Word,answer F x=outBit M (c*(x.length+1)^k) x.length (inBits x):=by
 obtain ⟨gs,hs,ht⟩:=h
 let F:=fun n=>assemble (toWiring (gs n) (hs n).1)
 have hu:Uniform F Nand.code:=by
  have eq:(fun n=>serial n (gs n))=(fun n=>(F n).code Nand.code):=
   funext fun n=>serial_eq n (gs n) (hs n).1
  rw[eq] at ht
  exact ht
 refine ⟨F,hu,SizeBd.uniform_polySize F Nand.code hu,fun n=>assemble_fresh _,?_⟩
 intro x
 obtain ⟨v,hi,hz,hv,ho⟩:=realize x (gs x.length) (hs x.length).1
 have he:v∘(@Fin.val x.length)=inBits x:=funext hi
 exact ho.trans (((hs x.length).2 v hz hv).trans (congrArg (outBit M _ x.length) he))
theorem uniform_bit(h:UC)(f:Word→Bool)
  (hf:PolyTransduces id (fun x=>[f x])):
  ∃F:∀n,Program Nand n,Uniform F Nand.code∧PolySize F∧
   (∀n,Fresh (F n))∧∀x,answer F x=if f x then 1 else 0:=by
 obtain ⟨m,M,c,k,ht⟩:=hf
 obtain ⟨F,hu,hs,hfr,ha⟩:=from_witness M c k (h m M c k)
 refine ⟨F,hu,hs,hfr,fun x=>?_⟩
 exact (ha x).trans (circuitBit_decides M (c*(x.length+1)^k) x (f x) (ht x))
theorem toNand(h:UC):P⊆UniformNand:=by
 rintro L ⟨f,hf,ha⟩
 obtain ⟨F,hu,hs,hfr,hv⟩:=uniform_bit h f hf
 refine ⟨F,hu,hs,hfr,fun x=>?_⟩
 rw[ha x,hv x]
 cases f x <;> decide
end Net

-- Enumerate output wires by layer. Compute each source from absolute offsets.
namespace Plan
open BitsIn
def kIx{s t:ℕ}:KeyW s t→ℕ
 | .inl q=>q.val
 | .inr (j,b)=>s+1+j.val*2+(if b then 1 else 0)
theorem keyIndex_lt{s t:ℕ}(i:KeyW s t):
  kIx i<(s+1)+(2*t+1)*2:=by
 rcases i with q | ⟨j,b⟩
 ·rw[kIx]
  omega
 ·cases b <;> simp only[kIx,Bool.false_eq_true,↓reduceIte] <;> omega
def keyAt(s t:ℕ) (k:Fin ((s+1)+(2*t+1)*2)):KeyW s t:=
 if h:k.val<s+1 then .inl ⟨k.val,h⟩
 else .inr (⟨(k.val-(s+1)) / 2,by omega⟩,decide ((k.val-(s+1)) % 2=1))
theorem keyIndex_keyAt(s t:ℕ)(k:Fin ((s+1)+(2*t+1)*2)):
  kIx (keyAt s t k)=k.val:=by
 unfold keyAt
 split
 ·rfl
 ·rw[kIx]
  split <;> simp only[decide_eq_true_eq] at*<;> omega
theorem keyAt_keyIndex{s t:ℕ}(i:KeyW s t):
  keyAt s t ⟨kIx i,keyIndex_lt i⟩=i:=by
 rcases i with q | ⟨j,b⟩
 ·simp[keyAt,kIx,q.isLt]
 ·have h:¬kIx (s:=s) (t:=t) (.inr (j,b))<s+1:=by
   rw[kIx]
   omega
  unfold keyAt
  rw[dite_eq_right h]
  apply congrArg Sum.inr
  apply Prod.ext
  ·apply Fin.ext
   simp only[kIx]
   split <;> omega
  ·cases b <;> simp only[kIx,Bool.false_eq_true,↓reduceIte,decide_eq_false_iff_not,
    decide_eq_true_eq] <;> omega
def keys(s t:ℕ):List (KeyW s t):=List.ofFn (keyAt s t)
theorem keys_length(s t:ℕ):(keys s t).length=(s+1)+(2*t+1)*2:=
 List.length_ofFn
theorem keys_all(s t:ℕ) (i:KeyW s t):i∈keys s t:=
 List.mem_ofFn.mpr ⟨⟨kIx i,keyIndex_lt i⟩,keyAt_keyIndex i⟩
theorem keys_nodup(s t:ℕ):(keys s t).Nodup:=by
 apply List.nodup_ofFn_ofInjective
 intro i j h
 apply Fin.ext
 rw[←keyIndex_keyAt s t i,←keyIndex_keyAt s t j,h]
theorem keys_get(s t:ℕ)(i:KeyW s t):
  (keys s t)[kIx i]'(by rw[keys_length]; exact keyIndex_lt i)=i:=by
 simp only[keys,List.getElem_ofFn]
 exact keyAt_keyIndex i
theorem keys_index(s t k:ℕ)(h:k<(keys s t).length):
  kIx ((keys s t)[k])=k:=by
 simp only[keys,List.getElem_ofFn]
 exact keyIndex_keyAt s t _
end Plan
namespace Plan
open BitsIn Net Lut
structure Tpl(s:ℕ) where
 ctrl:Fin (s+1)→ExprB (Ctrl s)
 sym:Bool→ExprB (Cell s)
variable {s:ℕ}
def fixed(M:Machine s):Tpl s:=⟨cForm M,sForm M⟩
def node(T:Tpl s)(t z:ℕ)(r:KeyW s (t+1)→ℕ)
  (b:ℕ):KeyW s t→Code
 | .inl i=>ExprB.block (r∘cWire t) z b (T.ctrl i)
 | .inr (j,d)=>ExprB.block (pins z r∘sWire t j) z b (T.sym d)
def bundle{J:Type} [DecidableEq J] (p:ℕ→J→Code)(b:ℕ):
  List J→Code×(J→ℕ)
 | []=>([],fun _=>0)
 | j::js=>
  let a:=p b j
  let rest:=bundle p (b+a.length) js
  (a++rest.1,fun k=>if k=j then b+a.length-1 else rest.2 k)
def rows(T:Tpl s)(z:ℕ):
  (t:ℕ)→ℕ→(KeyW s t→ℕ)→Code
 | 0,b,r=>
  let a:=r (.inr (0,true))
  [(a,a),(b,b)]
 | t+1,b,r=>
  let w:=bundle (node T t z r) b (keys s t)
  w.1++rows T z t (b+w.1.length) w.2
def circuit(T:Tpl s) (t n:ℕ):Code:=
 (n,n)::rows T n t (n+2) (pins n (@Fin.val n)∘inWire s t n)
theorem node_ok(M:Machine s):
  ∀(t z b:ℕ) (r:KeyW s (t+1)→ℕ),
   z+1<b→(∀i,r i<b)→∀j:KeyW s t,
    let a:=node (fixed M) t z r b j
    Holds Prior b a∧b+a.length-1<b+a.length∧
     ∀v:ℕ→Fin 2,v z=0→v (z+1)=1→
      Holds (SatB v) b a→v (b+a.length-1)=layer M t (v∘r) j:=by
 intro t z b r hz hr j
 have hzero:z<b:=by omega
 rcases j with i | ⟨j,d⟩
 ·dsimp only[node,fixed]
  let f:=cForm M i
  rw[ExprB.block_length]
  refine ⟨ExprB.block_before _ _ _ _ hzero (fun k=>hr _),by omega,?_⟩
  intro v hv _ hc
  rw[show b+(f.cost+2)-1=b+f.cost+1 by omega]
  exact ExprB.block_value _ _ _ _ v hv hc
 ·dsimp only[node,fixed]
  let f:=sForm M d
  rw[ExprB.block_length]
  refine ⟨ExprB.block_before _ _ _ _ hzero (fun k=>pins_before hz hr _),by omega,?_⟩
  intro v hv ho hc
  rw[show b+(f.cost+2)-1=b+f.cost+1 by omega,
    ExprB.block_value _ _ _ _ v hv hc,layer]
  change ExprB.eval ((v∘pins z r)∘sWire t j) f=_
  rw[pins_eval z r v hv ho]
theorem bundle_ok{J:Type} [DecidableEq J] (p:ℕ→J→Code)
  (z start:ℕ) (f:(ℕ→Fin 2)→J→Fin 2)
  (one:∀b,start≤b→∀j,let a:=p b j
   Holds Prior b a∧b+a.length-1<b+a.length∧
    ∀v:ℕ→Fin 2,v z=0→v (z+1)=1→
     Holds (SatB v) b a→v (b+a.length-1)=f v j)
  (js:List J) (b:ℕ) (hb:start≤b):
  let w:=bundle p b js
  Holds Prior b w.1∧
   (∀j∈js,w.2 j<b+w.1.length)∧∀v:ℕ→Fin 2,
    v z=0→v (z+1)=1→Holds (SatB v) b w.1→∀j∈js,v (w.2 j)=f v j:=by
 induction js generalizing b with
 | nil=>simp[bundle,Holds]
 | cons j js ih=>
  have step:=one b hb j
  have rest:=ih (b+(p b j).length) (by omega)
  dsimp only[bundle] at step rest ⊢
  obtain ⟨ba,ho,va⟩:=step
  obtain ⟨bc,hr,vc⟩:=rest
  refine ⟨(holdsCat _ _ _ _).mpr ⟨ba,bc⟩,?_,?_⟩
  ·intro k hk
   rw[length_append]
   split
   ·omega
   ·rename_i ne
    have:=hr k ((List.mem_cons.mp hk).resolve_left ne)
    omega
  ·intro v hz hu hv k hk
   obtain ⟨h₁,h₂⟩:=(holdsCat _ _ _ _).mp hv
   split
   ·rename_i eq
    subst k
    exact va v hz hu h₁
   ·rename_i ne
    exact vc v hz hu h₂ k ((List.mem_cons.mp hk).resolve_left ne)
end Plan
namespace Plan
open BitsIn Net Lut
variable {s:ℕ}
theorem rows_ok(M:Machine s):
  ∀(t z b:ℕ) (r:KeyW s t→ℕ),z+1<b→(∀j,r j<b)→
   let c:=rows (fixed M) z t b r
   Holds Prior b c∧
    ∀v:ℕ→Fin 2,v z=0→v (z+1)=1→Holds (SatB v) b c→
     v (b+c.length-1)=runBits M t (v∘r):=by
 have one:=node_ok M
 intro t
 induction t with
 | zero=>
  intro z b r hz hr
  let a:=r (.inr (0,true))
  have ha:a<b:=hr _
  refine ⟨⟨⟨ha,ha⟩,⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩,trivial⟩,?_⟩
  intro v _ _ h
  have h₁:v b=1-v a*v a:=h.1
  have h₂:v (b+1)=1-v b*v b:=h.2.1
  change v (b+1)=v a
  rw[h₂,h₁]
  exact (by decide:∀x:Fin 2,1-(1-x*x)*(1-x*x)=x) _
 | succ t ih=>
  intro z b r hz hr
  let p:=node (fixed M) t z r
  let w:=bundle p b (keys s t)
  have hw:=bundle_ok p z b (fun v=>layer M t (v∘r))
   (fun b' hb'=>one t z b' r (by omega) (fun i=>lt_of_lt_of_le (hr i) hb'))
   (keys s t) b le_rfl
  obtain ⟨ba,hp,va⟩:=hw
  have ht:=ih z (b+w.1.length) w.2 (by omega) (fun i=>hp i (keys_all _ _ i))
  obtain ⟨bc,vc⟩:=ht
  let c:=rows (fixed M) z t (b+w.1.length) w.2
  dsimp only[rows]
  refine ⟨(holdsCat _ _ _ _).mpr ⟨ba,bc⟩,?_⟩
  ·intro v h₀ h₁ hv
   obtain ⟨hA,hC⟩:=(holdsCat _ b w.1 c).mp hv
   have he:v∘w.2=layer M t (v∘r):=
    funext fun j=>va v h₀ h₁ hA j (keys_all _ _ j)
   change v (b+(w.1++c).length-1)=_
   rw[length_append,←Nat.add_assoc,runBits,←he]
   exact vc v h₀ h₁ hC
theorem circuit_ok(M:Machine s):
  ∀t n:ℕ,
   Spec M t n (circuit (fixed M) t n):=by
 have build:=rows_ok M
 intro t n
 let a:Fin n→ℕ:=Fin.val
 let r:=pins n a∘inWire s t n
 have hr:∀j,r j<n+2:=fun j=>pins_before (by omega)
  (fun i:Fin n=>show a i<n+2 from Nat.lt_trans i.isLt (by omega)) (inWire s t n j)
 let c:=rows (fixed M) n t (n+2) r
 obtain ⟨bc,vc⟩:=build t n (n+2) r (Nat.lt_succ_self _) hr
 change Spec M t n ((n,n)::c)
 refine ⟨⟨⟨Nat.lt_succ_self _,Nat.lt_succ_self _⟩,bc⟩,?_⟩
 intro v hz hv
 have hv1:v (n+1)=1-v n*v n:=hv.1
 have ho:v (n+1)=1:=by simp[hv1,hz]
 have hports:v∘r=readSrc (v∘a)∘inWire s t n:=by
  change (v∘pins n a)∘inWire s t n=_
  rw[pins_eval n a v hz ho]
 rw[length_cons,show n+(c.length+1)=n+2+c.length-1 by omega]
 exact (vc v hz ho hv.2).trans (congrArg (runBits M t) hports)
def description(T:Tpl s) (c k n:ℕ):Word:=
 serial n (circuit T (c*(n+1)^k) n)
def Generator:Prop:=
 ∀(s:ℕ) (M:Machine s) (c k:ℕ),
  PolyTransduces (fun n=>List.replicate n true) (description (fixed M) c k)
theorem fromGen(g:Generator):UC:=by
 intro m M c k
 have h:=circuit_ok M
 exact ⟨fun n=>circuit (fixed M) (c*(n+1)^k) n,fun n=>h _ n,g m M c k⟩
end Plan
namespace Plan
open BitsIn Lut
variable {s t:ℕ}
def cWid(T:Tpl s) (q:Fin (s+1)):ℕ:=(T.ctrl q).cost+2
def sWid(T:Tpl s) (d:Bool):ℕ:=(T.sym d).cost+2
def width(T:Tpl s):KeyW s t→ℕ
 | .inl q=>cWid T q
 | .inr (_,d)=>sWid T d
theorem node_length(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ)
  (j:KeyW s t):(node T t z r b j).length=width T j:=by
 rcases j with q | ⟨i,d⟩ <;> simp only[node,ExprB.block_length,width,cWid,sWid]
def cPre(T:Tpl s) (k:ℕ):ℕ:=
 ∑ i∈Finset.range k,if h:i<s+1 then cWid T ⟨i,h⟩ else 0
def cCost(T:Tpl s):ℕ:=cPre T (s+1)
def sCost(T:Tpl s):ℕ:=sWid T false+sWid T true
def offset(T:Tpl s) (k:ℕ):ℕ:=
 if k≤s+1 then cPre T k
 else
  let u:=k-(s+1)
  cCost T+sCost T*(u / 2)+(if u % 2=1 then sWid T false else 0)
theorem offset_zero(T:Tpl s):offset T 0=0:=by
 simp[offset,cPre]
theorem offset_even(T:Tpl s)(j:ℕ):
  offset T (s+1+j*2)=cCost T+sCost T*j:=by
 cases j with
 | zero=>simp[offset,cCost]
 | succ j=>
  rw[offset,ite_eq_right (by omega:¬s+1+(j+1)*2≤s+1)]
  simp
theorem offset_odd(T:Tpl s)(j:ℕ):
  offset T (s+1+j*2+1)=cCost T+sCost T*j+sWid T false:=by
 rw[offset,ite_eq_right (by omega:¬s+1+j*2+1≤s+1)]
 have hd:(s+1+j*2+1-(s+1))/2=j:=by omega
 have hm:(s+1+j*2+1-(s+1))%2=1:=by omega
 dsimp only
 rw[hd,ite_eq_left hm]
theorem offset_step(T:Tpl s)(i:KeyW s t):
  offset T (kIx i+1)=offset T (kIx i)+width T i:=by
 rcases i with q | ⟨j,d⟩
 ·have hi:=q.isLt
  have hpre (k:ℕ) (hk:k≤s+1):offset T k=cPre T k:=by
   rw[offset,ite_eq_left hk]
  rw[kIx,width,hpre (q.val+1) hi,hpre q.val (le_of_lt hi)]
  simp only[cPre,Finset.sum_range_succ,dite_eq_left hi]
 ·cases d with
  | false=>
   simp only[kIx,width,Bool.false_eq_true,↓reduceIte,Nat.add_zero,
    offset_even,offset_odd]
  | true=>
   simp only[kIx,width,↓reduceIte,offset_odd]
   rw[show s+1+j.val*2+1+1=s+1+(j.val+1)*2 by omega,offset_even,Nat.mul_succ]
   unfold sCost
   omega
theorem bundle_cursor{J:Type} [DecidableEq J] (p:ℕ→J→Code)
  (js:List J) (nd:js.Nodup) (f:ℕ→ℕ)
  (step:∀k (hk:k<js.length),f (k+1)=f k+(p (f k) js[k]).length):
  f 0+(bundle p (f 0) js).1.length=f js.length∧
  ∀k (hk:k<js.length),(bundle p (f 0) js).2 js[k]=f (k+1)-1:=by
 induction js generalizing f with
 | nil=>simp[bundle]
 | cons j js ih=>
  obtain ⟨hn,nd'⟩:=List.nodup_cons.mp nd
  have hs:f 0+(p (f 0) j).length=f 1:=(step 0 (by simp)).symm
  have tailStep (k:ℕ) (hk:k<js.length):
    f (k+1+1)=f (k+1)+(p (f (k+1)) js[k]).length:=
   step (k+1) (by simpa using hk)
  obtain ⟨hl,hw⟩:=ih nd' (fun k=>f (k+1)) tailStep
  constructor
  ·simp only[bundle,length_append,←Nat.add_assoc,hs,length_cons]
   exact hl
  ·intro k hk
   cases k with
   | zero=>simp[bundle,hs]
   | succ k=>
    have hk':k<js.length:=by simpa using hk
    have ne:js[k]≠j:=by
     intro eq
     exact hn (eq ▸ List.getElem_mem hk')
    simp only[List.getElem_cons_succ,bundle,hs,ite_eq_right ne]
    exact hw k hk'
theorem bundle_layout(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ):
  let w:=bundle (node T t z r) b (keys s t)
  w.1.length=cCost T+sCost T*(2*t+1)∧
   ∀i:KeyW s t,w.2 i=b+offset T (kIx i)+width T i-1:=by
 let f:=fun k=>b+offset T k
 have step (k:ℕ) (hk:k<(keys s t).length):
   f (k+1)=f k+(node T t z r (f k) (keys s t)[k]).length:=by
  have h:=offset_step T ((keys s t)[k])
  rw[keys_index] at h
  dsimp only[f]
  rw[node_length,h,Nat.add_assoc]
 have full:=bundle_cursor (node T t z r) (keys s t) (keys_nodup s t) f step
 dsimp only[f] at full
 rw[offset_zero,Nat.add_zero] at full
 obtain ⟨hl,hw⟩:=full
 constructor
 ·rw[keys_length,offset_even] at hl
  exact Nat.add_left_cancel hl
 ·intro i
  have h:=hw (kIx i) (by rw[keys_length]; exact keyIndex_lt i)
  rw[keys_get,offset_step,←Nat.add_assoc] at h
  exact h
theorem bundle_length(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ):
  (bundle (node T t z r) b (keys s t)).1.length=cCost T+sCost T*(2*t+1):=
 (bundle_layout T t z b r).1
theorem bundle_ctrl(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ)
  (q:Fin (s+1)):
  (bundle (node T t z r) b (keys s t)).2 (.inl q)=
   b+cPre T q.val+cWid T q-1:=by
 rw[(bundle_layout T t z b r).2,kIx,width,offset,
  ite_eq_left (show q.val≤s+1 by omega)]
theorem bundle_cell(T:Tpl s)(t z b:ℕ)(r:KeyW s (t+1)→ℕ)
  (j:Fin (2*t+1)) (d:Bool):
  (bundle (node T t z r) b (keys s t)).2 (.inr (j,d))=
   b+cCost T+sCost T*j.val+
    (if d then sCost T else sWid T false)-1:=by
 rw[(bundle_layout T t z b r).2,kIx,width]
 cases d with
 | false=>
  simp only[Bool.false_eq_true,↓reduceIte,Nat.add_zero,offset_even]
  omega
 | true=>
  simp only[↓reduceIte,offset_odd,sCost]
  omega
theorem rows_length(T:Tpl s)(z t b:ℕ)(r:KeyW s t→ℕ):
  (rows T z t b r).length=2+cCost T*t+sCost T*t^2:=by
 induction t generalizing b with
 | zero=>simp[rows]
 | succ t ih=>
  rw[rows,length_append,ih,bundle_length]
  ring
theorem circuit_length(T:Tpl s)(t n:ℕ):
  (circuit T t n).length=3+cCost T*t+sCost T*t^2:=by
 rw[circuit,length_cons,rows_length]
 omega
end Plan
namespace Plan
open BitsIn Lut Net
variable {s:ℕ}
def remWork(T:Tpl s) (r:ℕ):ℕ:=cCost T*r+sCost T*r^2
theorem workLeft_step(T:Tpl s)(r:ℕ):
  remWork T (r+1)=remWork T r+(cCost T+sCost T*(2*r+1)):=by
 unfold remWork
 ring
theorem workLeft_mono(T:Tpl s){r t:ℕ}(h:r≤t):
  remWork T r≤remWork T t:=by
 unfold remWork
 exact Nat.add_le_add (Nat.mul_le_mul_left _ h)
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
def front(T:Tpl s) (n t r:ℕ):ℕ:=
 n+2+(remWork T t-remWork T r)
theorem front_input(T:Tpl s) (n t:ℕ):front T n t t=n+2:=by
 simp[front]
theorem front_step(T:Tpl s)(n t r:ℕ)(h:r+1≤t):
  front T n t (r+1)+(cCost T+sCost T*(2*r+1))=front T n t r:=by
 have hm:=workLeft_mono T h
 have hs:=workLeft_step T r
 unfold front
 omega
def cAddr(T:Tpl s) (n t r:ℕ) (q:Fin (s+1)):ℕ:=
 if r=t then (if q.val=0 then n+1 else n)
 else front T n t (r+1)+cPre T q.val+cWid T q-1
def sAddr(T:Tpl s) (n t r j:ℕ) (d:Bool):ℕ:=
 if r=t then
  if j<r then n
  else if j-r<n then (if d then j-r else n+1) else n
 else front T n t (r+1)+cCost T+sCost T*j+
  (if d then sCost T else sWid T false)-1
def addr(T:Tpl s)(n t r:ℕ):KeyW s r→ℕ
 | .inl q=>cAddr T n t r q
 | .inr (j,d)=>sAddr T n t r j.val d
theorem addr_input(T:Tpl s)(n t:ℕ):
  addr T n t t=pins n (@Fin.val n)∘inWire s t n:=by
 funext i
 rcases i with q | ⟨j,d⟩
 ·simp[addr,cAddr,inWire,pins]
 ·by_cases h:j.val<t
  ·simp[addr,sAddr,inWire,pins,h]
  ·by_cases he:j.val-t<n
   ·cases d <;> simp[addr,sAddr,inWire,pins,h,he]
   ·simp[addr,sAddr,inWire,pins,h,he]
theorem addr_layer(T:Tpl s)(n t r:ℕ)(h:r+1≤t)
  (x:KeyW s (r+1)→ℕ):
  (bundle (node T r n x) (front T n t (r+1)) (keys s r)).2=addr T n t r:=by
 have hn:r≠t:=by omega
 funext i
 rcases i with q | ⟨j,d⟩
 ·rw[bundle_ctrl,addr,cAddr,ite_eq_right hn]
 ·rw[bundle_cell,addr,sAddr,ite_eq_right hn]
theorem stream_bundle{J:Type} [DecidableEq J] (p:ℕ→J→Code)
  (js:List J) (a:J→ℕ) (f:ℕ→ℕ)
  (atKey:∀k (hk:k<js.length),a js[k]=f k)
  (step:∀k (hk:k<js.length),f (k+1)=f k+(p (f k) js[k]).length):
  stream (f 0) (bundle p (f 0) js).1=
   js.flatMap (fun j=>stream (a j) (p (a j) j)):=by
 induction js generalizing f with
 | nil=>rfl
 | cons j js ih=>
  have hj:a j=f 0:=atKey 0 (by simp)
  have hs:f 0+(p (f 0) j).length=f 1:=(step 0 (by simp)).symm
  have indexed (k:ℕ) (hk:k<js.length):a js[k]=f (k+1):=
   atKey (k+1) (by simpa using hk)
  have tailStep (k:ℕ) (hk:k<js.length):
    f (k+1+1)=f (k+1)+(p (f (k+1)) js[k]).length:=
   step (k+1) (by simpa using hk)
  have rest:=ih (fun k=>f (k+1)) indexed tailStep
  simp only[bundle,streamCat,hs,flatMap_cons,hj]
  rw[show f 1=f (0+1) by rfl,rest]
def layerBytes(T:Tpl s) (n t r:ℕ):Word:=
 (keys s r).flatMap fun i=>
  let b:=front T n t (r+1)+offset T (kIx i)
  stream b (node T r n (addr T n t (r+1)) b i)
theorem layerBytes_eq(T:Tpl s)(n t r:ℕ):
  stream (front T n t (r+1))
   (bundle (node T r n (addr T n t (r+1))) (front T n t (r+1)) (keys s r)).1=
  layerBytes T n t r:=by
 let b:=front T n t (r+1)
 let p:=node T r n (addr T n t (r+1))
 let f:=fun k=>b+offset T k
 let a:=fun i:KeyW s r=>f (kIx i)
 have hk (k:ℕ) (h:k<(keys s r).length):a (keys s r)[k]=f k:=by
  dsimp only[a]
  rw[keys_index]
 have hs (k:ℕ) (h:k<(keys s r).length):
   f (k+1)=f k+(p (f k) (keys s r)[k]).length:=by
  have hi:=offset_step T ((keys s r)[k])
  rw[keys_index] at hi
  dsimp only[f,p]
  rw[node_length,hi,Nat.add_assoc]
 have e:=stream_bundle p (keys s r) a f hk hs
 rw[show f 0=b by simp[f,offset_zero]] at e
 exact e
def finalBytes(T:Tpl s) (n t:ℕ):Word:=
 let a:=sAddr T n t 0 0 true
 let b:=front T n t 0
 gateW b (a,a)++gateW (b+1) (b,b)
theorem rows_direct(T:Tpl s)(n t r:ℕ)(h:r≤t):
  stream (front T n t r) (rows T n r (front T n t r) (addr T n t r))=
   (List.range r).reverse.flatMap (layerBytes T n t)++finalBytes T n t:=by
 induction r with
 | zero=>
  simp[rows,stream,finalBytes,addr]
 | succ r ih=>
  rw[rows,streamCat,layerBytes_eq,bundle_length,front_step T n t r h,
   addr_layer T n t r h,ih (by omega),List.range_succ,List.reverse_append]
  simp only[List.reverse_singleton,singleton_append,flatMap_cons,append_assoc]
def headerBytes(T:Tpl s) (n t:ℕ):Word:=
 let g:=3+remWork T t
 field (g+1)++field (n+g)++field g++gateW (n+1) (n,n)
def direct(T:Tpl s) (n t:ℕ):Word:=
 headerBytes T n t++(List.range t).reverse.flatMap (layerBytes T n t)++finalBytes T n t
theorem serial_direct(T:Tpl s)(n t:ℕ):
  serial n (circuit T t n)=direct T n t:=by
 have h:=rows_direct T n t t le_rfl
 rw[front_input,addr_input] at h
 have count:(circuit T t n).length=3+remWork T t:=by
  rw[circuit_length,remWork,Nat.add_assoc]
 rw[serial,count,circuit,stream,h]
 simp only[direct,headerBytes,append_assoc]
theorem description_direct(T:Tpl s)(c k n:ℕ):
  description T c k n=direct T n (c*(n+1)^k):=serial_direct T n _
end Plan
namespace Plan
open BitsIn Lut Net
variable {s:ℕ}
def cPort(T:Tpl s)(n t r:ℕ):Ctrl s→ℕ
 | .inl q=>cAddr T n t (r+1) q
 | .inr d=>sAddr T n t (r+1) (r+1) d
def sPort(T:Tpl s)(n t r j:ℕ):Cell s→ℕ
 | .inl i=>cPort T n t r i
 | .inr (.inl _)=>if j=r then n+1 else n
 | .inr (.inr (d,b))=>sAddr T n t (r+1) (j+d.val) b
theorem controlPort_eq(T:Tpl s)(n t r:ℕ):
  cPort T n t r=addr T n t (r+1)∘cWire r:=by
 funext i
 cases i <;> rfl
theorem symbolPort_eq(T:Tpl s)(n t r:ℕ)(j:Fin (2*r+1)):
  sPort T n t r j.val=pins n (addr T n t (r+1))∘sWire r j:=by
 funext i
 rcases i with (q | b) | u | ⟨d,b⟩
 ·rfl
 ·rfl
 ·simp[sPort,pins,sWire]
 ·rfl
def numbered(T:Tpl s) (n t r k:ℕ):Word:=
 let b:=front T n t (r+1)+offset T k
 if h:k<s+1 then
  stream b (ExprB.block (cPort T n t r) n b (T.ctrl ⟨k,h⟩))
 else
  let u:=k-(s+1)
  stream b (ExprB.block (sPort T n t r (u / 2)) n b (T.sym (decide (u % 2=1))))
theorem numbered_key(T:Tpl s)(n t r:ℕ)(i:KeyW s r):
  numbered T n t r (kIx i)=
   let b:=front T n t (r+1)+offset T (kIx i)
   stream b (node T r n (addr T n t (r+1)) b i):=by
 rcases i with q | ⟨j,d⟩
 ·simp only[numbered,kIx,dite_eq_left q.isLt,controlPort_eq,node]
 ·let k:=s+1+j.val*2+(if d then 1 else 0)
  have h:¬k<s+1:=by unfold k; omega
  have hj:(k-(s+1))/2=j.val:=by unfold k; split <;> omega
  have hd:decide ((k-(s+1))%2=1)=d:=by
   unfold k
   cases d <;> simp only[Bool.false_eq_true,↓reduceIte,decide_eq_false_iff_not,
    decide_eq_true_eq] <;> omega
  unfold k at h hj hd
  rw[kIx]
  simp only[numbered,dite_eq_right h,hj,hd,symbolPort_eq,node]
end Plan

-- Express the exact serialization by arithmetic and bounded loops.
namespace Lang
abbrev Env:=List ℕ
def read(i:ℕ) (v:Env):ℕ:=v[i]?.getD 0
inductive Num:(Env→ℕ)→Prop
 | const (a:ℕ):Num (fun _=>a)
 | var (i:ℕ):Num (read i)
 | add {f g}:Num f→Num g→Num (fun v=>f v+g v)
 | sub {f g}:Num f→Num g→Num (fun v=>f v-g v)
 | mul {f g}:Num f→Num g→Num (fun v=>f v*g v)
 | cond {a b f g}:Num a→Num b→Num f→Num g→
   Num (fun v=>if a v<b v then f v else g v)
inductive Print:(Env→Word)→Prop
 | fieldOf {f}:Num f→Print (fun v=>field (f v))
 | nil:Print (fun _=>[])
 | append {f g}:Print f→Print g→Print (fun v=>f v++g v)
 | loop {f g}:Num f→Print g→
   Print (fun v=>(List.range (f v)).reverse.flatMap (fun i=>g (i::v)))
end Lang
namespace Lang
open Lut Net
theorem Num.pow{f} (hf:Num f) (k:ℕ):Num (fun v=>f v^k):=by
 induction k with
 | zero=>simpa using (Num.const 1)
 | succ k ih=>simp only[pow_succ]; exact ih.mul hf
theorem Num.iteEq{a b f g}(ha:Num a)(hb:Num b)(hf:Num f)(hg:Num g):
  Num (fun v=>if a v=b v then f v else g v):=by
 convert Num.cond ha hb hg (Num.cond hb ha hg hf) using 1
 funext v
 split_ifs <;> first | rfl | omega
theorem read_tail(i:ℕ) (v:Env):read i v.tail=read (i+1) v:=by
 cases v <;> rfl
theorem Num.comp{f}(hf:Num f)(p:Env→Env)
  (hp:∀i,Num (fun v=>read i (p v))):Num (fun v=>f (p v)):=by
 induction hf with
 | const a=>exact Num.const a
 | var i=>exact hp i
 | add _ _ i j=>exact i.add j
 | mul _ _ i j=>exact i.mul j
 | sub _ _ i j=>exact i.sub j
 | cond _ _ _ _ i j k l=>exact Num.cond i j k l
theorem Num.lift{f} (hf:Num f):Num (fun v=>f v.tail):=by
 apply hf.comp List.tail
 intro i
 simp only[read_tail]
 exact Num.var _
theorem Print.comp{f}(hf:Print f)(p:Env→Env)
  (hp:∀i,Num (fun v=>read i (p v))):Print (fun v=>f (p v)):=by
 induction hf generalizing p with
 | fieldOf h=>exact Print.fieldOf (h.comp p hp)
 | nil=>exact Print.nil
 | append _ _ i j=>exact (i p hp).append (j p hp)
 | @loop f g h _ ih=>
  let q:=fun v:Env=>read 0 v::p v.tail
  have hq:∀i,Num (fun v=>read i (q v)):=by
   intro i
   cases i with
   | zero=>exact Num.var 0
   | succ i=>exact (hp i).lift
  exact Print.loop (h.comp p hp) (ih q hq)
theorem flip_range(n:ℕ):
  (List.range n).reverse.map (fun i=>n-1-i)=List.range n:=by
 apply List.ext_getElem
 ·simp
 intro i hi hi'
 simp only[List.length_map,length_reverse,List.length_range] at hi hi'
 simp only[List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range]
 omega
theorem Print.loopFwd{f g}(hf:Num f)(hg:Print g):
  Print (fun v=>(List.range (f v)).flatMap (fun i=>g (i::v))):=by
 let p:=fun v:Env=>(f v.tail-1-read 0 v)::v.tail
 have hp:∀i,Num (fun v=>read i (p v)):=by
  intro i
  cases i with
  | zero=>exact (hf.lift.sub (Num.const 1)).sub (Num.var 0)
  | succ i=>exact (Num.var i).lift
 convert Print.loop hf (hg.comp p hp) using 1
 funext v
 conv=>lhs; rw[←flip_range (f v),List.flatMap_map]
 rfl
theorem Print.gate{b x y}(hb:Num b)(hx:Num x)(hy:Num y):
  Print (fun v=>gateW (b v) (x v,y v)):=
 (((Print.fieldOf (Num.const 0)).append (Print.fieldOf hx)).append
  (Print.fieldOf hy)).append (Print.fieldOf hb)
variable {I:Type}
theorem Num.output(p:ExprB I){a:I→Env→ℕ} {z b}
  (ha:∀i,Num (a i)) (hz:Num z) (hb:Num b):
  Num (fun v=>ExprB.output (fun i=>a i v) (z v) (b v) p):=by
 cases p with
 | zero=>exact hz
 | key i=>exact ha i
 | nand p q=>exact (hb.add (.const p.cost)).add (.const q.cost)
theorem Print.emit(p:ExprB I){a:I→Env→ℕ} {z b}
  (ha:∀i,Num (a i)) (hz:Num z) (hb:Num b):
  Print (fun v=>stream (b v) (ExprB.emit (fun i=>a i v) (z v) (b v) p)):=by
 induction p generalizing b with
 | zero=>exact Print.nil
 | key=>exact Print.nil
 | nand p q ip iq=>
  have hb':=hb.add (.const p.cost)
  simp only[ExprB.emit,streamCat,length_append,ExprB.emit_length,
   stream,append_nil]
  exact ((ip hb).append (iq hb')).append
   (Print.gate (hb.add (.const (p.cost+q.cost))) (Num.output p ha hz hb) (Num.output q ha hz hb'))
theorem Print.stream_block(p:ExprB I){a:I→Env→ℕ} {z b}
  (ha:∀i,Num (a i)) (hz:Num z) (hb:Num b):
  Print (fun v=>stream (b v) (ExprB.block (fun i=>a i v) (z v) (b v) p)):=by
 have hj:=hb.add (.const p.cost)
 have ho:=Num.output p ha hz hb
 simp only[ExprB.block,streamCat,ExprB.emit_length,stream,append_nil]
 exact (Print.emit p ha hz hb).append ((Print.gate hj ho ho).append
  (Print.gate (hj.add (.const 1)) hj hj))
end Lang
namespace Lang
open Plan Lut Net BitsIn
variable {s:ℕ}
def controlChunk(T:Tpl s) (n t r:ℕ) (q:Fin (s+1)):Word:=
 let b:=front T n t (r+1)+cPre T q.val
 stream b (ExprB.block (cPort T n t r) n b (T.ctrl q))
def symbolChunk(T:Tpl s) (n t r j:ℕ) (d:Bool):Word:=
 let b:=front T n t (r+1)+
  (cCost T+sCost T*j+(if d then sWid T false else 0))
 stream b (ExprB.block (sPort T n t r j) n b (T.sym d))
theorem numbered_control(T:Tpl s)(n t r:ℕ)(q:Fin (s+1)):
  numbered T n t r q.val=controlChunk T n t r q:=by
 have e:offset T q.val=cPre T q.val:=by
  rw[offset,ite_eq_left (show q.val≤s+1 by omega)]
 simp only[numbered,dite_eq_left q.isLt,e,controlChunk]
theorem numbered_presence(T:Tpl s)(n t r j:ℕ):
  numbered T n t r (s+1+j*2)=symbolChunk T n t r j false:=by
 have hn:¬s+1+j*2<s+1:=by omega
 have hd:(s+1+j*2-(s+1))/2=j:=by omega
 have hb:decide ((s+1+j*2-(s+1))%2=1)=false:=by
  rw[decide_eq_false_iff_not]; omega
 simp only[numbered,dite_eq_right hn,hd,hb,offset_even,symbolChunk,
  Bool.false_eq_true,↓reduceIte,Nat.add_zero]
theorem numbered_value(T:Tpl s)(n t r j:ℕ):
  numbered T n t r (s+1+j*2+1)=symbolChunk T n t r j true:=by
 have hn:¬s+1+j*2+1<s+1:=by omega
 have hd:(s+1+j*2+1-(s+1))/2=j:=by omega
 have hb:decide ((s+1+j*2+1-(s+1))%2=1)=true:=by
  rw[decide_eq_true_eq]; omega
 simp only[numbered,dite_eq_right hn,hd,hb,offset_odd,symbolChunk,↓reduceIte]
theorem pair_range(m a:ℕ)(F:ℕ→Word):
  (List.range (m*2)).flatMap (fun k=>F (a+k))=
  (List.range m).flatMap (fun j=>F (a+j*2)++F (a+j*2+1)):=by
 induction m with
 | zero=>rfl
 | succ m ih=>
  rw[Nat.succ_mul,List.range_succ,List.range_succ,List.range_succ]
  simp only[List.flatMap_append,flatMap_cons,flatMap_nil,
   append_nil,ih,append_assoc,Nat.add_assoc]
theorem layer_chunks(T:Tpl s)(n t r:ℕ):
  layerBytes T n t r=(List.finRange (s+1)).flatMap (controlChunk T n t r)++
   (List.range (2*r+1)).flatMap (fun j=>
    symbolChunk T n t r j false++symbolChunk T n t r j true):=by
 have index:(keys s r).map kIx=List.range ((s+1)+(2*r+1)*2):=by
  apply List.ext_getElem
  ·simp[keys_length]
  intro k hk hj
  simp only[List.getElem_map,keys_index,List.getElem_range]
 have states:(List.finRange (s+1)).map Fin.val=List.range (s+1):=by
  apply List.ext_getElem
  ·simp
  intro k hk hj
  simp
 have h:layerBytes T n t r=
   (List.range ((s+1)+(2*r+1)*2)).flatMap (numbered T n t r):=by
  rw[←index,List.flatMap_map]
  exact List.flatMap_congr fun i _=>(numbered_key T n t r i).symm
 rw[h,List.range_add,List.flatMap_append,List.flatMap_map,pair_range,
   ←states,List.flatMap_map]
 simp only[numbered_control,numbered_presence,numbered_value]
variable {n t r j:Env→ℕ}
theorem num_work(T:Tpl s)(ht:Num t):
  Num (fun v=>remWork T (t v)):=
 ((Num.const (cCost T)).mul ht).add ((Num.const (sCost T)).mul (ht.pow 2))
theorem num_front(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r):
  Num (fun v=>front T (n v) (t v) (r v)):=
 (hn.add (.const 2)).add ((num_work T ht).sub (num_work T hr))
theorem num_control(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (q:Fin (s+1)):Num (fun v=>cAddr T (n v) (t v) (r v) q):=by
 have h₀:=Num.iteEq (Num.const q.val) (Num.const 0) (hn.add (.const 1)) hn
 have hb:=num_front T hn ht (hr.add (.const 1))
 exact Num.iteEq hr ht h₀
  (((hb.add (.const (cPre T q.val))).add (.const (cWid T q))).sub (.const 1))
theorem num_tape(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (hj:Num j) (d:Bool):Num (fun v=>sAddr T (n v) (t v) (r v) (j v) d):=by
 have h₀:Num (fun v=>if d then j v-r v else n v+1):=by
  cases d
  ·exact hn.add (.const 1)
  ·exact hj.sub hr
 have init:=Num.cond hj hr hn (Num.cond (hj.sub hr) hn h₀ hn)
 have hb:=num_front T hn ht (hr.add (.const 1))
 have base:=(hb.add (.const (cCost T))).add ((Num.const (sCost T)).mul hj)
 exact Num.iteEq hr ht init
  ((base.add (.const (if d then sCost T else sWid T false))).sub (.const 1))
theorem num_controlPort(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (i:Ctrl s):Num (fun v=>cPort T (n v) (t v) (r v) i):=by
 rcases i with q | d
 ·exact num_control T hn ht (hr.add (.const 1)) q
 ·exact num_tape T hn ht (hr.add (.const 1)) (hr.add (.const 1)) d
theorem num_symbolPort(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (hj:Num j) (i:Cell s):Num (fun v=>sPort T (n v) (t v) (r v) (j v) i):=by
 rcases i with q | u | ⟨d,b⟩
 ·exact num_controlPort T hn ht hr q
 ·exact Num.iteEq hj hr (hn.add (.const 1)) hn
 ·exact num_tape T hn ht (hr.add (.const 1)) (hj.add (.const d.val)) b
theorem print_controlChunk(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (q:Fin (s+1)):Print (fun v=>controlChunk T (n v) (t v) (r v) q):=by
 have hb:=(num_front T hn ht (hr.add (.const 1))).add (.const (cPre T q.val))
 exact Print.stream_block (T.ctrl q) (a:=fun i v=>cPort T (n v) (t v) (r v) i)
  (num_controlPort T hn ht hr) hn hb
theorem print_symbolChunk(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r)
  (hj:Num j) (d:Bool):
  Print (fun v=>symbolChunk T (n v) (t v) (r v) (j v) d):=by
 have hcell:=(Num.const (cCost T)).add ((Num.const (sCost T)).mul hj)
 have hb:=(num_front T hn ht (hr.add (.const 1))).add
  (hcell.add (.const (if d then sWid T false else 0)))
 exact Print.stream_block (T.sym d)
  (a:=fun i v=>sPort T (n v) (t v) (r v) (j v) i)
  (num_symbolPort T hn ht hr hj) hn hb
theorem print_list{I:Type}(is:List I)(f:Env→I→Word)
  (h:∀i,Print (fun v=>f v i)):Print (fun v=>is.flatMap (f v)):=by
 induction is with
 | nil=>exact Print.nil
 | cons i is ih=>exact (h i).append ih
theorem print_layer(T:Tpl s)(hn:Num n)(ht:Num t)(hr:Num r):
  Print (fun v=>layerBytes T (n v) (t v) (r v)):=by
 simp only[layer_chunks]
 have left:=print_list (List.finRange (s+1))
  (fun v=>controlChunk T (n v) (t v) (r v)) (print_controlChunk T hn ht hr)
 have pair:=print_symbolChunk T hn.lift ht.lift hr.lift (Num.var 0)
 have cells:=Print.loopFwd (((Num.const 2).mul hr).add (.const 1))
  ((pair false).append (pair true))
 exact left.append cells
theorem print_header(T:Tpl s)(hn:Num n)(ht:Num t):
  Print (fun v=>headerBytes T (n v) (t v)):=by
 have hg:=(Num.const 3).add (num_work T ht)
 exact (((Print.fieldOf (hg.add (.const 1))).append (Print.fieldOf (hn.add hg))).append
  (Print.fieldOf hg)).append (Print.gate (hn.add (.const 1)) hn hn)
theorem print_final(T:Tpl s)(hn:Num n)(ht:Num t):
  Print (fun v=>finalBytes T (n v) (t v)):=by
 have ha:=num_tape T hn ht (.const 0) (.const 0) true
 have hb:=num_front T hn ht (.const 0)
 exact (Print.gate hb ha ha).append (Print.gate (hb.add (.const 1)) hb hb)
theorem print_direct(T:Tpl s)(hn:Num n)(ht:Num t):
  Print (fun v=>direct T (n v) (t v)):=by
 have body:=print_layer T hn.lift ht.lift (Num.var 0)
 exact ((print_header T hn ht).append (Print.loop ht body)).append (print_final T hn ht)
theorem printDesc(T:Tpl s)(c k:ℕ):
  Print (fun v=>description T c k (read 0 v)):=by
 simp only[description_direct]
 exact print_direct T (Num.var 0) ((Num.const c).mul (((Num.var 0).add (.const 1)).pow k))
end Lang
namespace CB
theorem bump(n c k:ℕ):n+c*(n+1)^k+1≤(c+1)*(n+1)^(k+1):=by
 have hp:1≤(n+1)^k:=Nat.one_le_pow _ _ (by omega)
 have h1:(n+1)^k≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_right _ (by omega)
 have h2:n+1≤(n+1)^(k+1):=by
  rw[pow_succ]
  exact Nat.le_mul_of_pos_left _ hp
 have h3:=Nat.mul_le_mul_left c h1
 rw[Nat.add_mul,one_mul]
 omega
end CB

-- Compose single-tape transducers with a blank left tape at every boundary.
namespace BindTM
abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
abbrev tick{s:ℕ} (M:Machine s) (v:Option (Cfg s)):=v.bind (TM0.step M)
def inl{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+1+1):=⟨q.val,by omega⟩
def inr(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+1+1):=⟨s+1+q.val,by omega⟩
def liftC{a b:ℕ} (f:Fin (a+1)→Fin (b+1)) (z:Cfg a):Cfg b:=⟨f z.q,z.Tape⟩
def join{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+1):=fun q a=>
 if h:q.val<s+1 then
  match M ⟨q.val,h⟩ a with
  | some (j,u)=>some (inl r j,u)
  | none=>some (inr s (0:Fin (r+1)),.write a)
 else (N ⟨q.val-(s+1),by omega⟩ a).map (fun ju=>(inr s ju.1,ju.2))
theorem sim{a b:ℕ}(M:Machine a)(P:Machine b)(f:Fin (a+1)→Fin (b+1))
  (h:∀q c j u,M q c=some (j,u)→P (f q) c=some (f j,u))
  (x y:Cfg a) (k:ℕ) (he:(tick M)^[k] (some x)=some y):
  (tick P)^[k] (some (liftC f x))=some (liftC f y):=by
 induction k generalizing y with
 | zero=>
  simp only[Function.iterate_zero_apply,Option.some.injEq] at he ⊢
  rw[he]
 | succ k ih=>
  rw[Function.iterate_succ_apply'] at he ⊢
  cases hw:(tick M)^[k] (some x) with
  | none=>rw[hw] at he; change (none:Option (Cfg a))=some y at he; cases he
  | some z=>
   rw[hw] at he
   rw[ih z hw]
   change TM0.step M z=some y at he
   simp only[TM0.step,Option.map_eq_some_iff] at he
   rcases he with ⟨⟨j,u⟩,hh,rfl⟩
   change (P (f z.q) z.Tape.head).map _=_
   rw[h _ _ _ _ hh]
   cases u <;> rfl
theorem left_sim{s r:ℕ}(M:Machine s)(N:Machine r) (q c j u)
  (h:M q c=some (j,u)):join M N (inl r q) c=some (inl r j,u):=by
 simp[join,inl,q.isLt,h]
theorem right_step{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1)) (c):
  join M N (inr s q) c=(N q c).map (fun ju=>(inr s ju.1,ju.2)):=by
 have ha:¬(inr s q).val<s+1:=by simp only[inr]; omega
 simp only[join,dite_eq_right ha]
 have hq:(⟨(inr s q).val-(s+1),by simp only[inr]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp only[inr]
  omega
 rw[hq]
def Clean{s:ℕ} (M:Machine s) (x y:Word) (t:ℕ):Prop:=
 ∃(k:ℕ) (z:Cfg s),k≤t∧(tick M)^[k] (some (TM0.init (x.map some)))=some z∧
  TM0.step M z=none∧z.Tape=Tape.mk₁ (y.map some)
theorem transport{s r:ℕ}(M:Machine s)(N:Machine r)(x y:Word)(i j t l:ℕ)
  (h:Clean M x y i) (v:Cfg r) (hl:l≤j)
  (hr:(tick N)^[l] (some (TM0.init (y.map some)))=some v)
  (hn:TM0.step N v=none) (ht:j+(i+1)≤t):
  ∃k,k≤t∧(tick (join M N))^[k] (some (TM0.init (x.map some)))=
   some (liftC (inr s) v)∧TM0.step (join M N) (liftC (inr s) v)=none:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 have h1:=sim M (join M N) (inl r) (left_sim M N) _ _ _ he
 have h2:tick (join M N) (some (liftC (inl r) u))=
   some (liftC (inr s) (TM0.init (y.map some):Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  have hw:join M N (inl r u.q) u.Tape.head=
    some (inr s (0:Fin (r+1)),.write u.Tape.head):=by
   simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_
  rw[hw]
  change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_
  rw[Tape.write_self,hy]
  rfl
 have h3:=sim N (join M N) (inr s) (by
  intro q c a d hstep
  rw[right_step,hstep]
  rfl) (TM0.init (y.map some)) v l hr
 have htime:l+(k+1)≤t:=by omega
 refine ⟨l+(k+1),htime,?_,?_⟩
 ·change (tick (join M N))^[l+(k+1)] (some (liftC (inl r) (TM0.init (x.map some):Cfg s)))=_
  rw[Function.iterate_add_apply,Function.iterate_succ_apply' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none
  rw[right_step,hnv]
  rfl
theorem bind_clean{s r:ℕ}(M:Machine s)(N:Machine r)(x y z:Word)(i j t:ℕ)
  (h:Clean M x y i) (g:Clean N y z j) (ht:j+(i+1)≤t):
  Clean (join M N) x z t:=by
 obtain ⟨l,v,hl,hr,hn,hz⟩:=g
 obtain ⟨k,hk,he,hh⟩:=transport M N x y i j t l h v hl hr hn ht
 exact ⟨k,liftC (inr s) v,hk,he,hh,hz⟩
def PC{ι:Type} (x y:ι→Word):Prop:=
 ∃(s:ℕ) (M:Machine s) (a p:ℕ),∀i,Clean M (x i) (y i) (a*((x i).length+1)^p)
theorem forget{s:ℕ}{M:Machine s}{x y:Word}{t:ℕ}(h:Clean M x y t):
  OutputsWithin M x y t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
 rw[hy]
 exact Tape.mk'_right₀ _ _
theorem clock{s:ℕ}{M:Machine s}{x y:Word}(a p b q:ℕ)
  (h:Clean M x y (a*(x.length+1)^p)):
  b*(y.length+1)^q+(a*(x.length+1)^p+1)≤
   ((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q):=by
 let u:=x.length+1
 have hu:1≤u:=Nat.succ_pos _
 have ha:y.length+1≤(a+1)*u^(p+1):=
  le_trans (Nat.succ_le_succ (SizeBd.output_bound M _ _ _ (forget h)))
   (CB.bump _ a p)
 have hM:a*u^p+1≤(a+1)*u^(p+(p+1)*q):=by
  calc
   _≤(a+1)*u^p:=by
    rw[Nat.add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hu) _
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_right _ _))
 have hN:b*(y.length+1)^q≤(b*(a+1)^q)*u^(p+(p+1)*q):=by
  calc
   _≤b*((a+1)*u^(p+1))^q:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
   _=(b*(a+1)^q)*u^((p+1)*q):=by rw[mul_pow,pow_mul,mul_assoc]
   _≤_:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (Nat.le_add_left _ _))
 rw[Nat.add_mul,Nat.add_comm _ (a*_+1)]
 exact Nat.add_le_add hM hN
theorem seqC{ι:Type}{x y z:ι→Word}(h:PC x y)(g:PC y z):
  PC x z:=by
 obtain ⟨s,M,a,p,run⟩:=h
 obtain ⟨r,N,b,q,run'⟩:=g
 refine ⟨s+r+1,join M N,(a+1)+b*(a+1)^q,p+(p+1)*q,fun i=>?_⟩
 exact bind_clean M N _ _ _ _ _ _ (run i) (run' i) (clock a p b q (run i))
end BindTM
namespace UnaryGenerator
abbrev Store:=Tape (Option Bool)
def right(l r:Word):Store:=Tape.mk₂ (l.map some) (r.map some)
def left(l r:Word):Store:=
 ⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk (r.map some)⟩
theorem turn_left(l r:Word):(right l r).move .left=left l r:=by
 simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',ListBlank.cons_head_tail]
theorem turn_right(l r:Word):(left l r).move .right=right l r:=by
 rw[←turn_left,Tape.move_left_right]
end UnaryGenerator

-- Unary registers support insertion, deletion, saturated subtraction and copying.
namespace Reg
open BindTM
open UnaryGenerator (right left turn_left turn_right)
variable {s:ℕ}
def R(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,right l r⟩
def L(q:Fin (s+1)) (l r:Word):Cfg s:=⟨q,left l r⟩
def run(M:Machine s) (x y:Cfg s) (k:ℕ):Prop:=
 (tick M)^[k] (some x)=some y
theorem chain{M:Machine s}{x y z:Cfg s}{i j:ℕ}
  (f:run M x y i) (g:run M y z j):run M x z (i+j):=by
 unfold run at*
 rw[Nat.add_comm,Function.iterate_add_apply,f,g]
theorem moveL{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (right l r).head=some (q',.move .left)):
  run M (R q l r) (L q' l r) 1:=by
 change (M q (right l r).head).map _=_
 rw[h]
 change some (⟨q',(right l r).move .left⟩:Cfg s)=_
 rw[turn_left]
 rfl
theorem moveR{M:Machine s}{q q':Fin (s+1)}(l r:Word)
  (h:M q (left l r).head=some (q',.move .right)):
  run M (L q l r) (R q' l r) 1:=by
 change (M q (left l r).head).map _=_
 rw[h]
 change some (⟨q',(left l r).move .right⟩:Cfg s)=_
 rw[turn_right]
 rfl
def embed(i:ℕ) (q:Fin (s+1)):Fin (i+s+1):=⟨i+q.val,by omega⟩
def seek(i:ℕ) (M:Machine s):Machine (i+s):=fun q a=>
 if h:q.val< i then
  if a=some false then some (⟨q.val+1,by omega⟩,.move .right)
  else some (q,.move .right)
 else (M ⟨q.val-i,by omega⟩ a).map (fun p=>(embed i p.1,p.2))
theorem seek_step(i:ℕ)(M:Machine s)(q:Fin (s+1))(a:Option Bool):
  seek i M (embed i q) a=(M q a).map (fun p=>(embed i p.1,p.2)):=by
 have h:¬(embed i q).val< i:=by simp only[embed]; omega
 simp only[seek,dite_eq_right h]
 have e:(⟨(embed i q).val-i,by simp only[embed]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp only[embed]
  omega
 rw[e]
def cntAt(s i j:ℕ) (h:j≤ i):Fin (i+s+1):=⟨j,by omega⟩
theorem cross(M:Machine s)(i j:ℕ)(hj:j< i)(n:ℕ)(l r:Word):
  run (seek i M) (R (cntAt s i j hj.le) l (field n++r))
   (R (cntAt s i (j+1) hj) ((field n).reverse++l) r) (field n).length:=by
 induction n generalizing l with
 | zero=>
  have hs:seek i M (cntAt s i j hj.le) (some false)=
    some (cntAt s i (j+1) hj,.move .right):=by
   simp[seek,cntAt,hj]
  change (seek i M (cntAt s i j hj.le) (some false)).map _=_
  rw[hs]
  rfl
 | succ n ih=>
  have hs:seek i M (cntAt s i j hj.le) (some true)=
    some (cntAt s i j hj.le,.move .right):=by
   simp[seek,cntAt,hj]
  have h:run (seek i M)
    (R (cntAt s i j hj.le) l (true::(field n++r)))
    (R (cntAt s i j hj.le) (true::l) (field n++r)) 1:=by
   change (seek i M (cntAt s i j hj.le) (some true)).map _=_
   rw[hs]
   rfl
  have he:field (n+1)=true::field n:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,List.reverse_cons,append_assoc,
   singleton_append,length_cons,Nat.add_comm (field n).length 1]
  exact chain h (ih (true::l))
theorem seek_fields(M:Machine s)(i:ℕ)(xs:List ℕ)(j:ℕ)
  (hj:j+xs.length=i) (l r:Word):
  run (seek i M)
   (R (cntAt s i j (by omega)) l (xs.flatMap field++r))
   (R (embed i (0:Fin (s+1))) ((xs.flatMap field).reverse++l) r)
   (xs.flatMap field).length:=by
 induction xs generalizing j l with
 | nil=>
  simp only[List.length_nil,Nat.add_zero] at hj
  subst j
  rfl
 | cons n xs ih=>
  rw[length_cons] at hj
  have h₁:=cross M i j (by omega) n l (xs.flatMap field++r)
  have h₂:=ih (j+1) (by omega) ((field n).reverse++l)
  rw[flatMap_cons,append_assoc,List.reverse_append,
   append_assoc,length_append]
  exact chain h₁ h₂
theorem seek_clean(i:ℕ)(M:Machine s)(xs:List ℕ)(hx:xs.length=i)
  (r y:Word) (t k:ℕ) (z:Cfg s)
  (h:run M (R 0 (xs.flatMap field).reverse r) z k)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some))
  (ht:(xs.flatMap field).length+k≤t):
  Clean (seek i M) (xs.flatMap field++r) y t:=by
 have h₀:=seek_fields M i xs 0 (by omega) [] r
 rw[append_nil] at h₀
 have h₁:=sim M (seek i M) (embed i) (by
  intro q a j u hu
  rw[seek_step,hu]
  rfl) _ _ _ h
 have h₂:run (seek i M)
   (R (embed i (0:Fin (s+1))) (xs.flatMap field).reverse r) (liftC (embed i) z) k:=h₁
 refine ⟨_,liftC (embed i) z,ht,chain h₀ h₂,?_,hy⟩
 have hn:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 change (seek i M (embed i z.q) z.Tape.head).map _=none
 rw[seek_step,hn]
 rfl
end Reg
namespace Reg
open BindTM
def carry(b:Bool):Fin 6:=if b then 2 else 1
def relay(b:Bool):Fin 6:=if b then 4 else 3
def push(b:Bool):Machine 5:=fun q a=>
 match q.val with
 | 0=>some (carry b,.move .left)
 | 1=>some (match a with | none=>5 | some d=>relay d,.write (some false))
 | 2=>some (match a with | none=>5 | some d=>relay d,.write (some true))
 | 3=>some (1,.move .left)
 | 4=>some (2,.move .left)
 | _=>none
theorem carry_run(b d:Bool)(l r:Word):
  run (push b) (L (carry d) l r) (R 5 [] (l.reverse++d::r)) (2*l.length+1):=by
 induction l generalizing d r with
 | nil=>cases d <;> rfl
 | cons a l ih=>
  have h:run (push b) (L (carry d) (a::l) r) (L (carry a) l (d::r)) 2:=by
   cases a <;> cases d <;> rfl
  rw[List.reverse_cons,append_assoc,singleton_append,length_cons,
   show 2*(l.length+1)+1=2+(2*l.length+1) by omega]
  exact chain h (ih a (d::r))
theorem push_run(b:Bool)(p r:Word):
  run (push b) (R 0 p.reverse r) (R 5 [] (p++b::r)) (2*p.length+2):=by
 have h:run (push b) (R 0 p.reverse r) (L (carry b) p.reverse r) 1:=
  moveL _ _ rfl
 have h':=carry_run b b p.reverse r
 rw[List.reverse_reverse,length_reverse] at h'
 rw[show 2*p.length+2=1+(2*p.length+1) by omega]
 exact chain h h'
def pop(keepZero:Bool):Machine 9:=fun q a=>
 match q.val with
 | 0=>if keepZero && decide (a=some false) then some (9,.move .left)
     else some (1,.move .left)
 | 1=>
  match a with
  | none=>some (5,.move .right)
  | some d=>some (if d then 3 else 2,.move .right)
 | 2=>some (4,.write (some false))
 | 3=>some (4,.write (some true))
 | 4=>some (8,.move .left)
 | 5=>some (6,.write none)
 | 6=>some (7,.move .right)
 | 8=>some (1,.move .left)
 | 9=>if a.isSome then some (9,.move .left) else some (7,.move .right)
 | _=>none
theorem pull(z b:Bool)(l r:Word):
  run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:List (Option Bool)):=
   Quotient.sound (show BlankRel [none] ([]:List (Option Bool)) from Or.inr ⟨1,rfl⟩)
  have h₀:run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1:=moveL _ _ rfl
  have h₁:run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1:=moveR _ _ rfl
  have h₂:run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2:=by
   change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩:Cfg 9)=_
   rw[he]
   rfl
  exact chain (i:=2) (j:=2) (chain (i:=1) (j:=1) h₀ h₁) h₂
 | cons a l ih=>
  have h:run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4:=by
   cases a <;> rfl
  rw[List.reverse_cons,append_assoc,singleton_append,length_cons,
   show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih a (a::r))
theorem pop_run(z b:Bool)(p r:Word)(h:z=false∨b=true):
  run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p++r)) (4*p.length+4):=by
 have e:tick (pop z) (some (R 0 p.reverse (b::r)))=
   tick (pop z) (some (R 8 p.reverse (b::r))):=by
  rcases h with rfl | rfl
  ·rfl
  ·cases z <;> rfl
 have hr:=pull z b p.reverse r
 rw[List.reverse_reverse,length_reverse] at hr
 unfold run at hr ⊢
 rw[Function.iterate_succ_apply] at hr ⊢
 rw[e,hr]
theorem back(l r:Word):
  run (pop true) (L 9 l r) (R 7 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1:=rfl
  rw[List.reverse_cons,append_assoc,singleton_append,
   length_cons,show l.length+1+1=1+(l.length+1) by omega]
  exact chain h (ih (b::r))
theorem keep_run(p r:Word):
  run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p++false::r)) (p.length+2):=by
 have h:run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1:=
  moveL _ _ rfl
 have h':=back p.reverse (false::r)
 rw[List.reverse_reverse,length_reverse] at h'
 rw[show p.length+2=1+(p.length+1) by omega]
 exact chain h h'
end Reg
namespace Reg
open BindTM
theorem insert_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (push b)) (xs.flatMap field++r) (xs.flatMap field++b::r)
   (3*((xs.flatMap field++r).length+1)^1):=by
 refine seek_clean i (push b) xs hx r _ _ _ _ (push_run b (xs.flatMap field) r) rfl rfl ?_
 rw[pow_one,length_append]
 omega
theorem delete_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(b:Bool)(r:Word):
  Clean (seek i (pop false)) (xs.flatMap field++b::r) (xs.flatMap field++r)
   (5*((xs.flatMap field++b::r).length+1)^1):=by
 refine seek_clean i (pop false) xs hx (b::r) _ _ _ _
  (pop_run false b (xs.flatMap field) r (Or.inl rfl)) rfl rfl ?_
 rw[pow_one,length_append]
 omega
theorem dec_clean(i:ℕ)(xs:List ℕ)(hx:xs.length=i)(m:ℕ)(r:Word):
  Clean (seek i (pop true)) (xs.flatMap field++(field m++r))
   (xs.flatMap field++(field (m-1)++r))
   (5*((xs.flatMap field++(field m++r)).length+1)^1):=by
 rw[pow_one,length_append]
 cases m with
 | zero=>
  refine seek_clean i (pop true) xs hx (false::r) _ _ _ _
   (keep_run (xs.flatMap field) r) rfl rfl ?_
  omega
 | succ m=>
  have he:field (m+1)=true::field m:=by rw[field,List.replicate_succ]; rfl
  rw[he,cons_append,Nat.add_sub_cancel]
  refine seek_clean i (pop true) xs hx (true::(field m++r)) _ _ _ _
   (pop_run true true (xs.flatMap field) (field m++r) (Or.inr rfl)) rfl rfl ?_
  omega
variable {ι:Type}
theorem insAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++r j)
   (fun j=>(xs j).flatMap field++b::r j):=
 ⟨i+5,seek i (push b),3,1,fun j=>insert_clean i (xs j) (hx j) b (r j)⟩
theorem delAt(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (b:ι→Bool) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++b j::r j)
   (fun j=>(xs j).flatMap field++r j):=
 ⟨i+9,seek i (pop false),5,1,fun j=>delete_clean i (xs j) (hx j) (b j) (r j)⟩
theorem incr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j+1)++r j)):=by
 simpa only[field,List.replicate_succ,cons_append] using
  insAt i xs hx true (fun j=>field (m j)++r j)
theorem decr(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>(xs j).flatMap field++(field (m j-1)++r j)):=
 ⟨i+9,seek i (pop true),5,1,fun j=>dec_clean i (xs j) (hx j) (m j) (r j)⟩
end Reg
namespace LoopTM
open BindTM
def loop{s:ℕ} (M:Machine s):Machine (s+1):=fun q a=>
 Fin.cases
  (if a=some true then some ((0:Fin (s+1)).succ,.write a) else none)
  (fun r=>
   match M r a with
   | some (j,u)=>some (j.succ,u)
   | none=>some (0,.write a)) q
def start(s:ℕ) (x:Word):Cfg (s+1):=TM0.init (x.map some)
theorem guard_false{s:ℕ}(M:Machine s)(x:Word)(h:x.head?≠some true):
  TM0.step (loop M) (start s x)=none:=by
 cases x with
 | nil=>rfl
 | cons b x=>
  cases b with
  | false=>rfl
  | true=>exact (h rfl).elim
theorem enter{s:ℕ}(M:Machine s)(x:Word)(h:x.head?=some true):
  tick (loop M) (some (start s x))=
   some (liftC Fin.succ (TM0.init (x.map some):Cfg s)):=by
 cases x with
 | nil=>cases h
 | cons b x=>
  cases b with
  | false=>cases h
  | true=>rfl
theorem same_step{s:ℕ}(M:Machine s) (q a j u)(h:M q a=some (j,u)):
  loop M q.succ a=some (j.succ,u):=by
 simp[loop,h]
theorem return_to_guard{s:ℕ}(M:Machine s)(z:Cfg s)(y:Word)
  (hh:TM0.step M z=none) (hy:z.Tape=Tape.mk₁ (y.map some)):
  tick (loop M) (some (liftC Fin.succ z))=some (start s y):=by
 have hm:M z.q z.Tape.head=none:=by
  simpa only[TM0.step,Option.map_eq_none_iff] using hh
 have h:loop M z.q.succ z.Tape.head=some (0,.write z.Tape.head):=by
  simp[loop,hm]
 change (loop M z.q.succ z.Tape.head).map _=_
 rw[h]
 change some (⟨0,z.Tape.write z.Tape.head⟩:Cfg (s+1))=_
 rw[Tape.write_self,hy]
 rfl
theorem one_round{s:ℕ}(M:Machine s)(x y:Word)(t:ℕ)
  (go:x.head?=some true) (body:Clean M x y t):
  ∃k,k≤t∧(tick (loop M))^[k+2] (some (start s x))=some (start s y):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=body
 have run:=sim M (loop M) Fin.succ (same_step M) (TM0.init (x.map some)) z k he
 refine ⟨k,hk,?_⟩
 rw[Function.iterate_succ_apply',Function.iterate_succ_apply _ k,
  enter M x go,run,return_to_guard M z y hh hy]
theorem traverse{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  ∃m,m≤∑ i∈Finset.range k,(t i+2)∧
   (tick (loop M))^[m] (some (start s (x 0)))=some (start s (x k)):=by
 induction k with
 | zero=>exact ⟨0,Nat.zero_le _,rfl⟩
 | succ k ih=>
  obtain ⟨m,hm,run⟩:=ih (fun i hi=>go i (by omega)) (fun i hi=>body i (by omega))
  obtain ⟨l,hl,r⟩:=one_round M (x k) (x (k+1)) (t k) (go k (by omega)) (body k (by omega))
  refine ⟨l+2+m,?_,?_⟩
  ·rw[Finset.sum_range_succ]
   omega
  ·rw[Function.iterate_add_apply,run,r]
theorem trajectory_sum{s:ℕ}(M:Machine s)(x:ℕ→Word)(t:ℕ→ℕ)(k:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) (t i)):
  Clean (loop M) (x 0) (x k) (∑ i∈Finset.range k,(t i+2)):=by
 obtain ⟨m,hm,run⟩:=traverse M x t k go body
 exact ⟨m,start s (x k),hm,run,guard_false M (x k) stop,rfl⟩
theorem trajectory{s:ℕ}(M:Machine s)(x:ℕ→Word)(k t:ℕ)
  (go:∀i<k,(x i).head?=some true)
  (stop:(x k).head?≠some true)
  (body:∀i<k,Clean M (x i) (x (i+1)) t):
  Clean (loop M) (x 0) (x k) (k*(t+2)):=by
 simpa only[Finset.sum_const,Finset.card_range,smul_eq_mul]
  using trajectory_sum M x (fun _=>t) k go stop body
theorem monoC{s:ℕ}{M:Machine s}{x y:Word}{t t':ℕ}
  (h:Clean M x y t) (ht:t≤t'):Clean M x y t':=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=h
 exact ⟨k,z,le_trans hk ht,he,hh,hy⟩
theorem poly_trajectory{ι:Type}{s:ℕ}(M:Machine s)(x:ι→ℕ→Word)
  (k:ι→ℕ) (c d a p:ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∀i,k i≤c*((x i 0).length+1)^d)
  (body:∀i,∀j<k i,Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 refine ⟨s+1,loop M,c*(a+2),d+p,fun i=>?_⟩
 apply monoC (trajectory M (x i) (k i) _ (go i) (stop i) (body i))
 let n:=(x i 0).length+1
 have hp:1≤n^p:=Nat.one_le_pow _ _ (Nat.succ_pos _)
 have ht:a*n^p+2≤(a+2)*n^p:=by rw[Nat.add_mul]; omega
 calc
  _≤c*n^d*((a+2)*n^p):=Nat.mul_le_mul (count i) ht
  _=c*(a+2)*n^(d+p):=by rw[pow_add]; ring
abbrev Edge{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2<k e.1}
theorem iteratePC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)
  (go:∀i,∀j<k i,(x i j).head?=some true)
  (stop:∀i,(x i (k i)).head?≠some true)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1))):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 obtain ⟨c,d,hcount⟩:=count
 obtain ⟨b,q,hwidth⟩:=width
 obtain ⟨s,M,a,p,hrun⟩:=body
 apply poly_trajectory M x k c d (a*b^p) (q*p) go stop hcount
 intro i j hj
 apply monoC (hrun ⟨(i,j),hj⟩)
 calc
  _≤a*(b*((x i 0).length+1)^q)^p:=
   Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hwidth i j hj) p)
  _=a*b^p*((x i 0).length+1)^(q*p):=by rw[mul_pow,pow_mul,mul_assoc]
end LoopTM
namespace CondTM
open BindTM
def yes{s:ℕ} (r:ℕ) (q:Fin (s+1)):Fin (s+r+2+1):=⟨1+q.val,by omega⟩
def no(s:ℕ) {r:ℕ} (q:Fin (r+1)):Fin (s+r+2+1):=⟨s+2+q.val,by omega⟩
def branch{s r:ℕ} (M:Machine s) (N:Machine r):Machine (s+r+2):=fun q a=>
 if ha:q.val=0 then
  if a=some true then some (yes r (0:Fin (s+1)),.write a)
  else some (no s (0:Fin (r+1)),.write a)
 else if hb:q.val<s+2 then
  (M ⟨q.val-1,by omega⟩ a).map (fun u=>(yes r u.1,u.2))
 else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u=>(no s u.1,u.2))
theorem on_yes{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (s+1))(a:Option Bool):
  branch M N (yes r q) a=(M q a).map (fun u=>(yes r u.1,u.2)):=by
 have ha:(yes r q).val≠0:=by simp only[yes]; omega
 have hb:(yes r q).val<s+2:=by simp only[yes]; omega
 simp only[branch,dite_eq_right ha,dite_eq_left hb]
 have hq:(⟨(yes r q).val-1,by simp only[yes]; omega⟩:Fin (s+1))=q:=by
  apply Fin.ext
  simp[yes]
 rw[hq]
theorem on_no{s r:ℕ}(M:Machine s)(N:Machine r)(q:Fin (r+1))(a:Option Bool):
  branch M N (no s q) a=(N q a).map (fun u=>(no s u.1,u.2)):=by
 have ha:(no s q).val≠0:=by simp only[no]; omega
 have hb:¬(no s q).val<s+2:=by simp only[no]; omega
 simp only[branch,dite_eq_right ha,dite_eq_right hb]
 have hq:(⟨(no s q).val-(s+2),by simp only[no]; omega⟩:Fin (r+1))=q:=by
  apply Fin.ext
  simp[no]
 rw[hq]
theorem dispatch{s n:ℕ}(M:Machine s)(P:Machine n)(f:Fin (s+1)→Fin (n+1))
  (x y:Word) (t:ℕ)
  (start:P 0 (Tape.mk₁ (x.map some)).head=
   some (f 0,.write (Tape.mk₁ (x.map some)).head))
  (next:∀q a,P (f q) a=(M q a).map (fun u=>(f u.1,u.2)))
  (run:Clean M x y t):Clean P x y (t+1):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=run
 have h0:tick P (some (TM0.init (x.map some)))=
   some (liftC f (TM0.init (x.map some):Cfg s)):=by
  change (P 0 (Tape.mk₁ (x.map some)).head).map _=_
  rw[start]
  change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩:Cfg n)=_
  rw[Tape.write_self]
  rfl
 have h1:=sim M P f (by
  intro q c j u h
  rw[next,h]
  rfl) (TM0.init (x.map some)) z k he
 refine ⟨k+1,liftC f z,by omega,?_,?_,hy⟩
 ·rw[Function.iterate_succ_apply,h0,h1]
 ·have hz:M z.q z.Tape.head=none:=by
   simpa only[TM0.step,Option.map_eq_none_iff] using hh
  change (P (f z.q) z.Tape.head).map _=none
  rw[next,hz]
  rfl
theorem pad_time(n a b p q:ℕ)(hab:a≤b)(hpq:p≤q):
  a*(n+1)^p+1≤(b+1)*(n+1)^q:=by
 have h1:=Nat.mul_le_mul hab (Nat.pow_le_pow_right (Nat.succ_pos n) hpq)
 have h2:=Nat.one_le_pow q (n+1) (Nat.succ_pos n)
 rw[Nat.add_mul,one_mul]
 exact Nat.add_le_add h1 h2
theorem by_head{ι:Type}(x y:ι→Word)
  (ht:PC (fun i:{i // (x i).head?=some true}=>x i.val) (fun i=>y i.val))
  (hf:PC (fun i:{i // (x i).head?≠some true}=>x i.val) (fun i=>y i.val)):
  PC x y:=by
 obtain ⟨s,M,a,p,yesRun⟩:=ht
 obtain ⟨r,N,b,q,noRun⟩:=hf
 refine ⟨s+r+2,branch M N,a+b+1,p+q,fun i=>?_⟩
 by_cases h:(x i).head?=some true
 ·apply LoopTM.monoC _ (pad_time (x i).length a (a+b) p (p+q)
   (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  apply dispatch M (branch M N) (yes r) _ _ _ _ (on_yes M N) (yesRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head=some true:=by
   generalize x i=w at*
   cases w with
   | nil=>cases h
   | cons bit w=>exact h
  rw[he]
  rfl
 ·apply LoopTM.monoC _ (pad_time (x i).length b (a+b) q (p+q)
   (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  apply dispatch N (branch M N) (no s) _ _ _ _ (on_no M N) (noRun ⟨i,h⟩)
  have he:(Tape.mk₁ ((x i).map some)).head≠some true:=by
   generalize x i=w at*
   cases w with
   | nil=>exact h
   | cons bit w=>exact h
  simp only[branch,Fin.val_zero,dite_eq_left (rfl:(0:ℕ)=0),ite_eq_right he]
theorem remove_flag{ι:Type}(b:ι→Bool)(x:ι→Word):
  PC (fun i=>b i::x i) x:=
 Reg.delAt 0 (fun _=>[]) (fun _=>rfl) b x
theorem restrict{ι κ:Type}{x y:ι→Word}(h:PC x y)(f:κ→ι):
  PC (fun i=>x (f i)) (fun i=>y (f i)):=by
 obtain ⟨s,M,c,p,run⟩:=h
 exact ⟨s,M,c,p,fun i=>run (f i)⟩
end CondTM
namespace LoopTM
open BindTM CondTM
abbrev Reach{ι:Type} (k:ι→ℕ):={e:ι×ℕ // e.2≤k e.1}
theorem guardPC{ι:Type}(x:ι→ℕ→Word)(k:ι→ℕ)(guard:ι→ℕ→Bool)
  (go:∀i,∀j<k i,guard i j=true) (stop:∀i,guard i (k i)=false)
  (count:∃c d:ℕ,∀i,k i≤c*((x i 0).length+1)^d)
  (width:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1≤b*((x i 0).length+1)^q)
  (body:PC (fun e:Edge k=>x e.val.1 e.val.2)
    (fun e:Edge k=>x e.val.1 (e.val.2+1)))
  (checker:PC (fun e:Reach k=>x e.val.1 e.val.2)
    (fun e=>guard e.val.1 e.val.2::x e.val.1 e.val.2)):
  PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 let y (i:ι) (j:ℕ):Word:=guard i j::x i j
 have init:PC (fun i=>x i 0) (fun i=>y i 0):=
  CondTM.restrict checker (fun i=>⟨(i,0),Nat.zero_le _⟩)
 have iter:PC (fun e:Edge k=>y e.val.1 e.val.2)
   (fun e=>y e.val.1 (e.val.2+1)):=
  seqC
   (remove_flag (fun e:Edge k=>guard e.val.1 e.val.2) (fun e=>x e.val.1 e.val.2))
   (seqC body (CondTM.restrict checker
    (fun e:Edge k=>⟨(e.val.1,e.val.2+1),e.property⟩)))
 have done:PC (fun i=>y i (k i)) (fun i=>x i (k i)):=
  remove_flag (fun i=>guard i (k i)) (fun i=>x i (k i))
 refine seqC init (seqC ?_ done)
 apply iteratePC y k _ _ _ _ iter
 ·intro i j hj
  simp[y,go i j hj]
 ·intro i
  simp[y,stop i]
 ·obtain ⟨c,d,hc⟩:=count
  refine ⟨c,d,fun i=>le_trans (hc i) ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)
 ·obtain ⟨b,q,hb⟩:=width
  refine ⟨b+1,q,fun i j hj=>?_⟩
  rw[show (y i j).length=(x i j).length+1 from rfl]
  exact le_trans (Nat.succ_le_succ (hb i j hj))
   (le_trans (pad_time _ b b q q le_rfl le_rfl)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp[y]) _)))
end LoopTM
namespace CondTM
open BindTM Reg
def remember(b:Bool):Fin 4:=if b then 2 else 1
def readback:Machine 3:=fun q a=>
 match q.val with
 | 0=>some (remember (a.getD false),.move .left)
 | 1=>if a.isSome then some (1,.move .left) else some (3,.write (some false))
 | 2=>if a.isSome then some (2,.move .left) else some (3,.write (some true))
 | _=>none
theorem remember_left(b:Bool)(l r:Word):
  run readback (L (remember b) l r) (R 3 [] (b::(l.reverse++r))) (l.length+1):=by
 induction l generalizing r with
 | nil=>cases b <;> rfl
 | cons v l ih=>
  have h:run readback (L (remember b) (v::l) r) (L (remember b) l (v::r)) 1:=by
   cases b <;> rfl
  simpa only[List.reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using Reg.chain h (ih (v::r))
theorem readback_run(l r:Word):
  run readback (R 0 l.reverse r) (R 3 [] (r.headD false::(l++r))) (l.length+2):=by
 have h:run readback (R 0 l.reverse r) (L (remember (r.headD false)) l.reverse r) 1:=by
  apply Reg.moveL
  cases r <;> rfl
 have g:=remember_left (r.headD false) l.reverse r
 rw[List.reverse_reverse,length_reverse] at g
 rw[show l.length+2=1+(l.length+1) by omega]
 exact Reg.chain h g
theorem peek{ι:Type}(k:ℕ)(l:ι→List ℕ)(rest:ι→Word)
  (hlen:∀i,(l i).length=k):
  PC (fun i=>(l i).flatMap field++rest i)
   (fun i=>(rest i).headD false::((l i).flatMap field++rest i)):=by
 refine ⟨k+3,seek k readback,2,1,fun i=>?_⟩
 apply seek_clean k readback (l i) (hlen i) (rest i) _ _ _ _
  (readback_run ((l i).flatMap field) (rest i)) rfl rfl
 rw[length_append,pow_one]
 omega
end CondTM
namespace Reg
open BindTM LoopTM
variable {ι:Type}
def layout(p:Word) (a b c:ℕ) (r:Word):Word:=
 field a++(field b++(p++(field c++r)))
theorem drain_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (a j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j+1) (a j+1) (c j-1) (r j)):=by
 have h₀:=decr (i+2) (fun j=>a j::a j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=incr 1 (fun j=>[a j]) (fun _=>rfl) a
  (fun j=>(xs j).flatMap field++(field (c j-1)++r j))
 have h₂:=incr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (a j+1)++((xs j).flatMap field++(field (c j-1)++r j)))
 simp only[flatMap_cons,flatMap_nil,append_nil,List.nil_append,
  append_assoc] at h₀ h₁ h₂
 exact seqC (seqC h₀ h₁) h₂
theorem refill_step(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (a b c:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (a j) (b j) (c j) (r j))
   (fun j=>layout ((xs j).flatMap field) (a j-1) (b j) (c j+1) (r j)):=by
 have h₀:=incr (i+2) (fun j=>a j::b j::xs j)
  (by intro j; simp[hx]) c r
 have h₁:=decr 0 (fun _=>[]) (fun _=>rfl) a
  (fun j=>field (b j)++((xs j).flatMap field++(field (c j+1)++r j)))
 simp only[flatMap_cons,flatMap_nil,List.nil_append,append_assoc] at h₀ h₁
 exact seqC h₀ h₁
def drain(p r:Word) (m j:ℕ):Word:=layout p j j (m-j) r
def refill(p r:Word) (m j:ℕ):Word:=layout p (m-j) m j r
theorem drain_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>drain ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[drain,Nat.sub_sub] using
  drain_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>e.val.2) (fun e=>m e.val.1-e.val.2) (fun e=>r e.val.1)
theorem refill_body(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun e:Edge m=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) e.val.2)
   (fun e=>refill ((xs e.val.1).flatMap field) (r e.val.1) (m e.val.1) (e.val.2+1)):=by
 simpa only[refill,Nat.sub_sub] using
  refill_step i (fun e:Edge m=>xs e.val.1) (fun e=>hx e.val.1)
   (fun e=>m e.val.1-e.val.2) (fun e=>m e.val.1) (fun e=>e.val.2) (fun e=>r e.val.1)
theorem posFld(n:ℕ)(hn:0<n)(r:Word):
  (field n++r).head?=some true:=by
 cases n with
 | zero=>omega
 | succ n=>rw[field,List.replicate_succ]; rfl
theorem restore(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j))
   (fun j=>layout ((xs j).flatMap field) 0 (m j) (m j) (r j)):=by
 have h:PC
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>refill ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine iteratePC (fun j=>refill ((xs j).flatMap field) (r j) (m j)) m
   ?_ ?_ ?_ ?_ (refill_body i xs hx m r)
  ·intro j t ht
   exact posFld (m j-t) (by omega) _
  ·intro j
   simp only[refill,layout,Nat.sub_self]
   exact fun h=>Bool.false_ne_true (Option.some.inj h)
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨1,1,fun j t ht=>?_⟩
   simp only[refill,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
 simpa only[refill,Nat.sub_zero,Nat.sub_self] using h
end Reg
namespace Reg
open BindTM LoopTM
variable {ι:Type}
theorem duplicate(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j))
   (fun j=>layout ((xs j).flatMap field) (m j) (m j) 0 (r j)):=by
 let guard (j:ι) (t:ℕ):=(field (m j-t)++r j).headD false
 have h:PC
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) 0)
   (fun j=>drain ((xs j).flatMap field) (r j) (m j) (m j)):=by
  refine guardPC (fun j=>drain ((xs j).flatMap field) (r j) (m j)) m guard
   ?_ ?_ ?_ ?_ (drain_body i xs hx m r) ?_
  ·intro j t ht
   have hp:=posFld (m j-t) (by omega) (r j)
   unfold guard
   revert hp
   cases (field (m j-t)++r j) <;> simp
  ·intro j
   simp only[guard,Nat.sub_self]
   rfl
  ·refine ⟨1,1,fun j=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,one_mul,pow_one]
   omega
  ·refine ⟨2,1,fun j t ht=>?_⟩
   simp only[drain,layout,field,length_append,length_replicate,pow_one]
   omega
  ·simpa only[drain,layout,guard,flatMap_cons,append_assoc] using
    CondTM.peek (i+2) (fun e:Reach m=>e.val.2::e.val.2::xs e.val.1)
     (fun e=>field (m e.val.1-e.val.2)++r e.val.1)
     (by intro e; simp[hx])
 simpa only[drain,Nat.sub_zero,Nat.sub_self] using h
theorem copy(i:ℕ)(xs:ι→List ℕ)(hx:∀j,(xs j).length=i)
  (m:ι→ℕ) (r:ι→Word):
  PC (fun j=>(xs j).flatMap field++(field (m j)++r j))
   (fun j=>field (m j)++((xs j).flatMap field++(field (m j)++r j))):=by
 let x (j:ι):=(xs j).flatMap field++(field (m j)++r j)
 have setup:PC x (fun j=>layout ((xs j).flatMap field) 0 0 (m j) (r j)):=
  seqC (insAt 0 (fun _=>[]) (fun _=>rfl) false x)
   (insAt 0 (fun _=>[]) (fun _=>rfl) false (fun j=>false::x j))
 have finish:=CondTM.remove_flag (fun _=>false) (fun j=>field (m j)++x j)
 exact seqC setup (seqC (duplicate i xs hx m r)
  (seqC (restore i xs hx m r) finish))
end Reg
namespace Reg
open BindTM
def terminate:Machine 3:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (0,.move .right) else some (1,.write (some false))
 | 1=>some (2,.move .left)
 | 2=>if a.isSome then some (2,.move .left) else some (3,.move .right)
 | _=>none
theorem rewind(l r:Word):
  run terminate (L 2 l r) (R 3 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run terminate (L 2 (b::l) r) (L 2 l (b::r)) 1:=rfl
  simpa only[List.reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using chain h (ih (b::r))
theorem seekEnd(l r:Word):
  run terminate (R 0 l r) (R 1 (r.reverse++l) [false]) (r.length+1):=by
 induction r generalizing l with
 | nil=>rfl
 | cons b r ih=>
  have h:run terminate (R 0 l (b::r)) (R 0 (b::l) r) 1:=rfl
  simpa only[List.reverse_cons,append_assoc,singleton_append,length_cons,
   Nat.one_add] using chain h (ih (b::l))
theorem initialField:PC (fun n=>List.replicate n true) field:=by
 refine ⟨3,terminate,3,1,fun n=>?_⟩
 let w:=List.replicate n true
 have a:=seekEnd [] w
 rw[append_nil] at a
 have b:run terminate (R 1 w.reverse [false]) (L 2 w.reverse [false]) 1:=moveL _ _ rfl
 have c:=rewind w.reverse [false]
 rw[length_reverse,List.reverse_reverse] at c
 have h:=chain (chain a b) c
 refine ⟨_,_,?_,h,rfl,rfl⟩
 simp only[w,length_replicate,pow_one]
 omega
end Reg
namespace Lang
open BindTM
variable {ι:Type}
def enc(v:Env) (w:Word):Word:=v.flatMap field++w
structure Frame(v r:ι→Env)(d:ℕ):Prop where
 size:∀i,(r i).length=d
 lookup:∀j,∃k:ℕ,∀i,read j (v i)=read k (r i)
 width:∀i,((v i).flatMap field).length≤((r i).flatMap field).length
def Eval(f:Env→ℕ):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>field (f (v i))++enc (r i) (w i))
def Writes(g:Env→Word):Prop:=
 ∀{ι:Type} {v r:ι→Env} {d:ℕ},Frame v r d→∀w:ι→Word,
  PC (fun i=>enc (r i) (w i))
   (fun i=>enc (r i) (g (v i)++w i))
theorem Frame.pre{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame v (fun i=>m i::r i) (d+1):=by
 refine ⟨fun i=>by simp[h.size],fun j=>?_,fun i=>?_⟩
 ·obtain ⟨k,hk⟩:=h.lookup j
  exact ⟨k+1,hk⟩
 ·simp only[flatMap_cons,length_append]
  exact (h.width i).trans (Nat.le_add_left _ _)
theorem Frame.extend{v r:ι→Env} {d}(h:Frame v r d)(m:ι→ℕ):
  Frame (fun i=>m i::v i) (fun i=>m i::r i) (d+1):=by
 refine ⟨(h.pre m).size,fun j=>?_,fun i=>?_⟩
 ·cases j with
  | zero=>exact ⟨0,fun i=>rfl⟩
  | succ j=>exact (h.pre m).lookup j
 ·simp only[flatMap_cons,length_append]
  exact Nat.add_le_add_left (h.width i) _
theorem Frame.pull{v r:ι→Env} {d}(h:Frame v r d){J:Type}(p:J→ι):
  Frame (v∘p) (r∘p) d:=by
 refine ⟨fun j=>h.size (p j),fun i=>?_,fun j=>h.width (p j)⟩
 obtain ⟨k,hk⟩:=h.lookup i
 exact ⟨k,fun j=>hk (p j)⟩
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
theorem markLen(m:ℕ):(field m).length=m+1:=by simp[field]
theorem pushConst(n:ℕ)(w:ι→Word):
  PC w (fun i=>field n++w i):=by
 induction n with
 | zero=>exact Reg.insAt 0 (fun _=>[]) (fun _=>rfl) false w
 | succ n ih=>
  exact seqC ih (Reg.incr 0 (fun _=>[]) (fun _=>rfl) (fun _=>n) w)
theorem down1(n:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (n i)++w i) (fun i=>field (n i-1)++w i):=
 Reg.decr 0 (fun _=>[]) (fun _=>rfl) n w
theorem countDn(k:ι→ℕ)(r:ι→ℕ→Word)
  (width:∃b q:ℕ,∀i,∀j<k i,(r i j).length≤b*(k i+(r i 0).length+1)^q)
  (step:PC (fun e:Edge k=>field (k e.val.1-e.val.2)++r e.val.1 e.val.2)
    (fun e=>field (k e.val.1-e.val.2)++r e.val.1 (e.val.2+1))):
  PC (fun i=>field (k i)++r i 0) (fun i=>r i (k i)):=by
 let x:=fun i j=>field (k i-j)++r i j
 have run:PC (fun i=>x i 0) (fun i=>x i (k i)):=by
  apply iteratePC x k
  ·intro i j hj
   have e:k i-j=(k i-(j+1))+1:=by omega
   simp[x,e,field,List.replicate_succ]
  ·intro i
   simp[x,field]
  ·refine ⟨1,1,fun i=>?_⟩
   simp only[x,length_append,markLen,pow_one,one_mul]
   omega
  ·obtain ⟨b,q,h⟩:=width
   refine ⟨b+1,max q 1,fun i j hj=>?_⟩
   simp only[x,length_append,markLen,Nat.sub_zero]
   have pos:1≤k i+1+(r i 0).length+1:=by omega
   have h1:=Nat.mul_le_mul_left b
    (Nat.pow_le_pow_left (show k i+(r i 0).length+1≤k i+1+(r i 0).length+1 by omega) q)
   have h2:=Nat.mul_le_mul_left b (Nat.pow_le_pow_right pos (le_max_left q 1))
   have h3:=Nat.pow_le_pow_right pos (le_max_right q 1)
   rw[pow_one] at h3
   rw[Nat.add_mul,one_mul]
   have h4:=h i j hj
   omega
  ·simpa only[x,Nat.sub_sub] using (seqC step
    (down1 (fun e:Edge k=>k e.val.1-e.val.2)
     (fun e=>r e.val.1 (e.val.2+1))))
 simp only[x,Nat.sub_self,Nat.sub_zero] at run
 exact seqC run (Reg.delAt 0 (fun _=>[]) (fun _=>rfl)
  (fun _=>false) (fun i=>r i (k i)))
theorem ignoreStep(x:ι→Word):PC x x:=by
 exact ⟨0,fun _ _=>none,0,0,fun i=>⟨0,Turing.TM0.init ((x i).map some),Nat.zero_le _,rfl,rfl,rfl⟩⟩
theorem wipe(k:ι→ℕ) (x:ι→Word):PC (fun i=>field (k i)++x i) x:=by
 apply countDn k (fun i _=>x i)
 ·exact ⟨1,1,fun i j _=>by rw[pow_one,one_mul];omega⟩
 ·exact ignoreStep _
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
theorem loadReg(j:ℕ):Eval (read j):=by
 intro ι v r d h w
 obtain ⟨k,hk⟩:=h.lookup j
 simp only[hk]
 by_cases p:k<d
 ·have lt (i:ι):k<(r i).length:=by rw[h.size]; exact p
  have len (i:ι):((r i).take k).length=k:=by
   rw[List.length_take,min_eq_left (lt i).le]
  have e (i:ι):enc (r i) (w i)=
    ((r i).take k).flatMap field++
     (field (read k (r i))++enc ((r i).drop (k+1)) (w i)):=by
   have e':=List.take_append_drop k (r i)
   rw[List.drop_eq_getElem_cons (lt i)] at e'
   have E:=congrArg (fun t=>enc t (w i)) e'.symm
   simpa only[enc,List.flatMap_append,flatMap_cons,append_assoc,read,
    List.getElem?_eq_getElem (lt i),Option.getD_some] using E
  simp only[e]
  exact Reg.copy k (fun i=>(r i).take k) len (fun i=>read k (r i))
   (fun i=>enc ((r i).drop (k+1)) (w i))
 ·have e (i:ι):read k (r i)=0:=by
   have l:(r i).length≤k:=by rw[h.size];omega
   simp[read,List.getElem?_eq_none l]
  simp only[e]
  exact pushConst 0 _
theorem sumPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i+b i)++w i):=by
 apply countDn b (fun i j=>field (a i+j)++w i)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.add_assoc] using
   Reg.incr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1+e.val.2) (fun e=>w e.val.1)
theorem diffPair(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i-b i)++w i):=by
 apply countDn b (fun i j=>field (a i-j)++w i)
 ·refine ⟨1,1,fun i j _=>?_⟩
  simp only[length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[flatMap_cons,flatMap_nil,append_nil,Nat.sub_sub] using
   Reg.decr 1 (fun e:Edge b=>[b e.val.1-e.val.2]) (fun _=>rfl)
    (fun e=>a e.val.1-e.val.2) (fun e=>w e.val.1)
theorem Eval.bin{f g}(h:Eval f)(q:Eval g)(op:ℕ→ℕ→ℕ)
  (two:∀{J:Type} (a b:J→ℕ) (w:J→Word),
   PC (fun i=>field (b i)++(field (a i)++w i))
    (fun i=>field (op (a i) (b i))++w i)):
  Eval (fun v=>op (f v) (g v)):=by
 intro ι v r d t w
 let a:=fun i=>f (v i)
 let b:=fun i=>g (v i)
 have hq:=q (t.pre a) w
 simp only[enc,flatMap_cons,append_assoc] at hq
 exact seqC (seqC (h t w) hq) (two a b (fun i=>enc (r i) (w i)))
theorem fieldHead(n:ℕ) (x:Word):(field n++x).head?=some true↔0<n:=by
 cases n with
 | zero=>simp[field]
 | succ n=>simp[field,List.replicate_succ]
theorem Eval.branch{a b f g}(ha:Eval a)(hb:Eval b)(hf:Eval f)(hg:Eval g):
  Eval (fun v=>if a v<b v then f v else g v):=by
 intro ι v r d t w
 let m:=fun i=>b (v i)-a (v i)
 let x:=fun i=>enc (r i) (w i)
 let z:=fun i=>field (m i)++x i
 have first:PC x z:=(Eval.bin hb ha Nat.sub diffPair) t w
 refine seqC first (CondTM.by_head z _ ?_ ?_)
 ·let J:={i // (z i).head?=some true}
  have he (i:J):a (v i.val)<b (v i.val):=Nat.sub_pos_iff_lt.mp
   ((fieldHead (m i.val) (x i.val)).mp i.property)
  simp only[he,ite_true]
  exact seqC (wipe (fun i:J=>m i.val) (fun i=>x i.val))
   (hf (t.pull (fun i:J=>i.val)) (fun i=>w i.val))
 ·let J:={i // (z i).head?≠some true}
  have he (i:J):¬a (v i.val)<b (v i.val):=fun hl=>i.property
   ((fieldHead (m i.val) (x i.val)).mpr (Nat.sub_pos_of_lt hl))
  simp only[he,ite_false]
  exact seqC (wipe (fun i:J=>m i.val) (fun i=>x i.val))
   (hg (t.pull (fun i:J=>i.val)) (fun i=>w i.val))
end Lang
namespace Lang
open BindTM LoopTM
variable {ι:Type}
private theorem accumulate(a t z:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (t i)++(field (a i)++(field (z i)++w i)))
   (fun i=>field (t i)++(field (a i)++(field (z i+a i)++w i))):=by
 let r:=fun i j=>field (t i)++(field (a i)++(field (z i+j)++w i))
 have duplicate:PC (fun i=>r i 0) (fun i=>field (a i)++r i 0):=by
  simpa only[r,Nat.add_zero,flatMap_cons,flatMap_nil,append_nil] using
   Reg.copy 1 (fun i=>[t i]) (fun _=>rfl) a (fun i=>field (z i)++w i)
 refine seqC duplicate (countDn a r ?_ ?_)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,pow_one,one_mul]
  omega
 ·simpa only[r,flatMap_cons,flatMap_nil,append_nil,append_assoc,
   Nat.add_assoc] using
   Reg.incr 3 (fun e:Edge a=>
    [a e.val.1-e.val.2,t e.val.1,a e.val.1]) (fun _=>rfl)
    (fun e=>z e.val.1+e.val.2) (fun e=>w e.val.1)
theorem product(a b:ι→ℕ)(w:ι→Word):
  PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (a i*b i)++w i):=by
 let r:=fun i j=>field (a i)++(field (a i*j)++w i)
 have setup:PC (fun i=>field (b i)++(field (a i)++w i))
   (fun i=>field (b i)++r i 0):=by
  simpa only[r,Nat.mul_zero,show field 0=[false] from rfl,cons_append,List.nil_append,
   flatMap_cons,flatMap_nil,append_nil,
   append_assoc] using
   Reg.insAt 2 (fun i=>[b i,a i]) (fun _=>rfl) false w
 refine seqC setup (seqC (countDn b r ?_ ?_)
  (wipe a (fun i=>field (a i*b i)++w i)))
 ·refine ⟨2,2,fun i j hj=>?_⟩
  simp only[r,length_append,markLen,Nat.mul_zero]
  let N:=b i+(a i+1+(0+1+(w i).length))+1
  have bound:a i*j≤N^2:=by
   rw[pow_two]
   exact Nat.mul_le_mul (by unfold N; omega) (by unfold N; omega)
  have linear:N≤N^2:=Nat.le_self_pow (by decide) _
  unfold N at bound linear
  omega
 ·simpa only[r,Nat.mul_succ] using
   accumulate (fun e:Edge b=>a e.val.1) (fun e=>b e.val.1-e.val.2)
    (fun e=>a e.val.1*e.val.2) (fun e=>w e.val.1)
end Lang
namespace Lang
private def Majorized(f:Env→ℕ):Prop:=
 ∃c k:ℕ,∀v:Env,f v≤c*((v.flatMap field).length+1)^k
private theorem major_const(a:ℕ):Majorized (fun _=>a):=
 ⟨a,0,by simp⟩
private theorem major_size:Majorized (fun v=>(v.flatMap field).length+1):=
 ⟨1,1,by simp⟩
private theorem major_mono{f g:Env→ℕ}(hf:Majorized f)
  (h:∀v,g v≤f v):Majorized g:=by
 obtain ⟨c,k,hk⟩:=hf
 exact ⟨c,k,fun v=>(h v).trans (hk v)⟩
private theorem major_add{f g:Env→ℕ}(hf:Majorized f)(hg:Majorized g):
  Majorized (fun v=>f v+g v):=by
 obtain ⟨c,k,hk⟩:=hf
 obtain ⟨d,l,hl⟩:=hg
 refine ⟨c+d,max k l,fun v=>?_⟩
 rw[Nat.add_mul]
 have pos:0<(v.flatMap field).length+1:=Nat.succ_pos _
 exact Nat.add_le_add
  ((hk v).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right pos (le_max_left k l))))
  ((hl v).trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right pos (le_max_right k l))))
private theorem major_mul{f g:Env→ℕ}(hf:Majorized f)(hg:Majorized g):
  Majorized (fun v=>f v*g v):=by
 obtain ⟨c,k,hk⟩:=hf
 obtain ⟨d,l,hl⟩:=hg
 refine ⟨c*d,k+l,fun v=>?_⟩
 rw[pow_add,mul_mul_mul_comm]
 exact Nat.mul_le_mul (hk v) (hl v)
private theorem read_le(v:Env) (i:ℕ):read i v≤(v.flatMap field).length:=by
 induction v generalizing i with
 | nil=>simp[read]
 | cons a v ih=>
  rw[flatMap_cons,length_append]
  cases i with
  | zero=>
   change a≤_
   simp[field]
   omega
  | succ i=>exact (ih i).trans (Nat.le_add_left _ _)
theorem Num.bound{f}(hf:Num f):
  ∃c k:ℕ,∀v:Env,f v≤c*((v.flatMap field).length+1)^k:=by
 change Majorized f
 induction hf with
 | const a=>exact major_const a
 | var i=>exact major_mono major_size (fun v=>(read_le v i).trans (Nat.le_succ _))
 | add _ _ a b=>exact major_add a b
 | sub _ _ a _=>exact major_mono a (fun _=>Nat.sub_le _ _)
 | mul _ _ a b=>exact major_mul a b
 | cond _ _ _ _ _ _ a b=>
  apply major_mono (major_add a b)
  intro v
  split <;> omega
private theorem calls_le{g:Env→Word}{c k:ℕ}
  (h:∀v:Env,(g v).length≤c*((v.flatMap field).length+1)^k)
  (v:Env) (j:ℕ):
  ((List.range j).reverse.flatMap (fun i=>g (i::v))).length≤
   c*(j+(v.flatMap field).length+1)^(k+1):=by
 let D:=j+(v.flatMap field).length+1
 have each (i:ℕ) (hi:i<j):(g (i::v)).length≤c*D^k:=by
  apply (h _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  dsimp only[D]
  simp only[flatMap_cons,length_append,field,length_replicate,
   length_cons,List.length_nil]
  omega
 have total (m:ℕ) (hm:m≤j):
   ((List.range m).reverse.flatMap (fun i=>g (i::v))).length≤c*D^k*m:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[List.range_succ,List.reverse_append,List.reverse_singleton,singleton_append,
    flatMap_cons,length_append,Nat.mul_succ,Nat.add_comm (c*D^k*m)]
   exact Nat.add_le_add (each m hm) (ih (by omega))
 change _≤c*D^(k+1)
 rw[pow_succ,←Nat.mul_assoc]
 exact (total j le_rfl).trans (Nat.mul_le_mul_left _ (show j≤D by unfold D; omega))
theorem Print.bound{g}(hg:Print g):
  ∃c k:ℕ,∀v:Env,(g v).length≤c*((v.flatMap field).length+1)^k:=by
 change Majorized (fun v=>(g v).length)
 induction hg with
 | fieldOf h=>
  apply major_mono (major_add h.bound (major_const 1))
  intro v
  simp[field]
 | nil=>exact major_const 0
 | append _ _ a b=>
  simp only[length_append]
  exact major_add a b
 | @loop f g hf _ ih=>
  obtain ⟨c,k,hk⟩:=ih
  obtain ⟨d,l,hl⟩:=major_add hf.bound major_size
  refine ⟨c*d^(k+1),l*(k+1),fun v=>?_⟩
  apply (calls_le hk v (f v)).trans
  rw[Nat.add_assoc,pow_mul,Nat.mul_assoc]
  have h:=Nat.pow_le_pow_left (hl v) (k+1)
  rw[mul_pow] at h
  exact Nat.mul_le_mul_left _ h
theorem Print.partial_bound{g}(hg:Print g):
  ∃c k:ℕ,∀(v:Env) (j:ℕ),
   ((List.range j).reverse.flatMap (fun i=>g (i::v))).length≤
    c*(j+(v.flatMap field).length+1)^k:=by
 obtain ⟨c,k,h⟩:=hg.bound
 exact ⟨c,k+1,calls_le h⟩
end Lang
namespace Lang
open BindTM LoopTM
private theorem enc_cons(m:ℕ)(r:Env)(w:Word):
  enc (m::r) w=field m++enc r w:=by
 simp only[enc,flatMap_cons,append_assoc]
theorem write_field{f:Env→ℕ} (ev:Eval f):Writes (fun v=>field (f v)):=by
 intro ι v r d h w
 let k:=fun i=>f (v i)
 let x:=fun i (j:ℕ)=>enc (r i) (field j++w i)
 have zero:PC (fun i=>field (k i)++enc (r i) (w i))
   (fun i=>field (k i)++x i 0):=by
  have e:=Reg.insAt (d+1) (fun i=>k i::r i)
   (fun i=>by simp[h.size]) false w
  simpa only[x,enc,flatMap_cons,append_assoc,
   show field 0=[false] from rfl,singleton_append] using e
 have width:∃b q:ℕ,∀i,∀j<k i,
   (x i j).length≤b*(k i+(x i 0).length+1)^q:=by
  refine ⟨1,1,fun i j hj=>?_⟩
  simp only[x,enc,length_append,markLen,pow_one,one_mul]
  omega
 have step:PC
   (fun e:Edge k=>field (k e.val.1-e.val.2)++x e.val.1 e.val.2)
   (fun e=>field (k e.val.1-e.val.2)++x e.val.1 (e.val.2+1)):=by
  have inc:=Reg.incr (d+1)
   (fun e:Edge k=>(k e.val.1-e.val.2)::r e.val.1)
   (fun e=>by simp[h.size]) (fun e=>e.val.2) (fun e=>w e.val.1)
  simpa only[x,enc,flatMap_cons,append_assoc] using inc
 exact seqC (ev h w) (seqC zero (countDn k x width step))
def doneText(g:Env→Word) (v:Env) (j:ℕ):Word:=
 (List.range j).reverse.flatMap (fun i=>g (i::v))
theorem done_succ(g:Env→Word)(v:Env)(j:ℕ):
  doneText g v (j+1)=g (j::v)++doneText g v j:=by
 simp only[doneText,List.range_succ,List.reverse_append,List.reverse_singleton,
  singleton_append,flatMap_cons]
private def dataW{ι:Type}(g:Env→Word)(v r:ι→Env)(w:ι→Word)
  (i:ι) (j:ℕ):Word:=
 field j++enc (r i) (doneText g (v i) j++w i)
private theorem payload_bound{ι:Type}{g:Env→Word}(hg:Print g)
  {v r:ι→Env} {d:ℕ} (h:Frame v r d) (k:ι→ℕ) (w:ι→Word):
  ∃b p:ℕ,∀i,∀j<k i,(dataW g v r w i j).length≤
   b*(k i+(dataW g v r w i 0).length+1)^p:=by
 obtain ⟨c,l,hc⟩:=hg.partial_bound
 refine ⟨c+1,max l 1,fun i j hj=>?_⟩
 let D:=k i+(dataW g v r w i 0).length+1
 have hd:D=k i+(1+((r i).flatMap field).length+(w i).length)+1:=by
  simp only[D,dataW,enc,length_append,markLen]
  have he:(doneText g (v i) 0).length=0:=rfl
  rw[he]
  omega
 have h₁:j+((v i).flatMap field).length+1≤D:=by
  have:=h.width i
  omega
 have pos:0<D:=by omega
 have h₂:(doneText g (v i) j).length≤c*D^(max l 1):=by
  apply (hc (v i) j).trans
  exact Nat.mul_le_mul_left c ((Nat.pow_le_pow_left h₁ l).trans
   (Nat.pow_le_pow_right pos (le_max_left l 1)))
 have h₃:=Nat.pow_le_pow_right pos (le_max_right l 1)
 rw[pow_one] at h₃
 change _≤(c+1)*D^(max l 1)
 rw[Nat.add_mul,one_mul]
 simp only[dataW,enc,length_append,markLen]
 omega
private theorem payload_step{ι:Type}{g:Env→Word}(body:Writes g)
  {v r:ι→Env} {d:ℕ} (h:Frame v r d) (k:ι→ℕ) (w:ι→Word):
  PC
   (fun e:Edge k=>field (k e.val.1-e.val.2)++dataW g v r w e.val.1 e.val.2)
   (fun e=>field (k e.val.1-e.val.2)++dataW g v r w e.val.1 (e.val.2+1)):=by
 let a:=fun e:Edge k=>e.val.1
 let j:=fun e:Edge k=>e.val.2
 let m:=fun e=>k (a e)-j e
 let rest:=fun e=>doneText g (v (a e)) (j e)++w (a e)
 have run:=body (((h.pull a).extend j).pre m) rest
 simp only[enc_cons,Function.comp_apply] at run
 have inc:=Reg.incr 1 (fun e=>[m e]) (fun _=>rfl) j
  (fun e=>enc (r (a e)) (g (j e::v (a e))++rest e))
 simp only[flatMap_cons,flatMap_nil,append_nil] at inc
 have both:=seqC run inc
 simpa only[dataW,done_succ,append_assoc,a,j,m,rest] using both
theorem write_loop{f:Env→ℕ}{g:Env→Word}(ev:Eval f)
  (hg:Print g) (body:Writes g):
  Writes (fun v=>(List.range (f v)).reverse.flatMap (fun i=>g (i::v))):=by
 intro ι v r d h w
 let k:=fun i=>f (v i)
 have init:=pushConst 0 (fun i=>enc (r i) (w i))
 have count:=ev (h.pre (fun _=>0)) w
 simp only[enc_cons] at count
 have start:PC (fun i=>enc (r i) (w i))
   (fun i=>field (k i)++dataW g v r w i 0):=by
  simpa only[dataW,k,show ∀x,doneText g x 0=[] from fun _=>rfl,
   List.nil_append] using seqC init count
 have loop:=countDn k (dataW g v r w) (payload_bound hg h k w)
  (payload_step body h k w)
 have finish:=wipe k (fun i=>enc (r i) (doneText g (v i) (k i)++w i))
 exact seqC (seqC start loop) finish
theorem Print.writes{g} (hg:Print g) (numbers:∀f,Num f→Eval f):Writes g:=by
 induction hg with
 | fieldOf hf=>exact write_field (numbers _ hf)
 | nil=>
  intro ι v r d h w
  exact ignoreStep _
 | @append f g _ _ left right=>
  intro ι v r d h w
  simpa only[append_assoc] using
   seqC (right h w) (left h (fun i=>g (v i)++w i))
 | loop hf hb body=>exact write_loop (numbers _ hf) hb body
end Lang
namespace Lang
open BindTM

-- Compile expressions, then run the resulting printer on unary input.
theorem evaluate(f:Env→ℕ) (hf:Num f):Eval f:=by
 induction hf with
 | const n=>intro ι v r d h w; exact pushConst n _
 | var j=>exact loadReg j
 | add _ _ a b=>exact a.bin b Nat.add sumPair
 | sub _ _ a b=>exact a.bin b Nat.sub diffPair
 | mul _ _ a b=>exact a.bin b Nat.mul product
 | cond _ _ _ _ a b c d=>exact a.branch b c d
theorem render{g:Env→Word}(h:Print g):
  PolyTransduces (fun n=>List.replicate n true) (fun n=>g [n]):=by
 have init:PC (fun n=>List.replicate n true) field:=
  Reg.initialField
 have single:Frame (fun n:ℕ=>[n]) (fun n=>[n]) 1:=
  ⟨fun _=>rfl,fun j=>⟨j,fun _=>rfl⟩,fun _=>le_rfl⟩
 have go:PC field (fun n=>field n++g [n]):=by
  simpa only[enc,flatMap_cons,flatMap_nil,append_nil] using
   h.writes evaluate single (fun _=>[])
 obtain ⟨s,M,c,k,hM⟩:=seqC (seqC init go) (wipe id (fun n=>g [n]))
 exact ⟨s,M,c,k,fun n=>forget (hM n)⟩
theorem generation:Plan.Generator:=by
 intro s M c k
 exact render (printDesc (Plan.fixed M) c k)
theorem nand_inclusion:P⊆UniformNand:=
 Net.toNand (Plan.fromGen generation)
theorem inclusion:P⊆BQP:=
 Set.Subset.trans nand_inclusion uniformNand_subset_BQP
end Lang

end PEqualBQP.Outside.L_end_24.PB


namespace PEqualBQP.Outside.L_end_24

open PEqualBQP.UniformLanguages
open Turing

abbrev Cfg (s : ℕ) := TM0.Cfg (Option Bool) (Fin (s + 1))

/-- One evaluation step as an `EvalsToInTime`. -/
def one {σ : Type} (f : σ → Option σ) (a b : σ) (h : f a = some b) :
    StateTransition.EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_refl 1⟩

def mono {σ : Type} {f : σ → Option σ} {a : σ} {b : Option σ} {m m' : ℕ}
    (h : StateTransition.EvalsToInTime f a b m) (hm : m ≤ m') :
    StateTransition.EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

/-- The patched machine. States `0..m` scan, `m+1` halts, `m+2..2m+1` rewind,
`2m+2+q` is state `q` of `M`. -/
def patch {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) : Machine (s + 2 * w.length + 2) :=
  fun q a =>
    if hq : q.val ≤ w.length then
      if a = w[q.val]? then
        if q.val < w.length then some (⟨q.val + 1, by omega⟩, .move .right)
        else some (⟨w.length + 1, by omega⟩, .write (some ans))
      else some (⟨2 * w.length + 2 - q.val, by omega⟩, .write a)
    else if q.val = w.length + 1 then none
    else if hq2 : q.val < 2 * w.length + 2 then some (⟨q.val + 1, by omega⟩, .move .left)
    else (M ⟨q.val - (2 * w.length + 2), by omega⟩ a).map
      fun p => (⟨p.1.val + (2 * w.length + 2), by have := p.1.isLt; omega⟩, p.2)

def liftC {s : ℕ} (m : ℕ) (z : Cfg s) : Cfg (s + 2 * m + 2) :=
  ⟨⟨z.q.val + (2 * m + 2), by omega⟩, z.Tape⟩

theorem lift_step {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) (z : Cfg s) :
    TM0.step (patch M w ans) (liftC w.length z) = (TM0.step M z).map (liftC w.length) := by
  rcases z with ⟨q, T⟩
  have hq : (⟨q.val + (2 * w.length + 2) - (2 * w.length + 2), by omega⟩ : Fin (s + 1)) = q :=
    Fin.ext (by simp)
  have h1 : ¬ (q.val + (2 * w.length + 2) ≤ w.length) := by omega
  have h2 : ¬ (q.val + (2 * w.length + 2) = w.length + 1) := by omega
  have h3 : ¬ (q.val + (2 * w.length + 2) < 2 * w.length + 2) := by omega
  simp only [TM0.step, liftC, patch, h1, h2, h3, dite_false, if_false, hq]
  cases M q T.head with
  | none => rfl
  | some p =>
    rcases p with ⟨q', act⟩
    cases act <;> rfl

theorem lift_iter {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) :
    ∀ (n : ℕ) (a : Cfg s) (b : Option (Cfg s)),
      (flip Option.bind (TM0.step M))^[n] (some a) = b →
      (flip Option.bind (TM0.step (patch M w ans)))^[n] (some (liftC w.length a)) =
        b.map (liftC w.length)
  | 0, a, b, h => by
    simp only [Function.iterate_zero, id] at h ⊢
    rw [← h]; rfl
  | n + 1, a, b, h => by
    rw [Function.iterate_succ_apply] at h ⊢
    have e1 : flip Option.bind (TM0.step (patch M w ans)) (some (liftC w.length a)) =
        (TM0.step M a).map (liftC w.length) := by
      simp only [flip, Option.bind_some]; exact lift_step M w ans a
    rw [e1]
    have e2 : flip Option.bind (TM0.step M) (some a) = TM0.step M a := by
      simp [flip]
    rw [e2] at h
    cases hs : TM0.step M a with
    | none =>
      rw [hs] at h
      have hnone : ∀ (σ : Type) (f : σ → Option σ) (m : ℕ),
          (flip Option.bind f)^[m] none = none := by
        intro σ f m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; simpa [flip] using ihm
      rw [hnone] at h
      rw [Option.map_none, hnone, ← h]; rfl
    | some mid =>
      rw [hs] at h
      exact lift_iter M w ans n mid b h

theorem getI_map_some (x : Word) (i : ℕ) : (x.map some).getI i = x[i]? := by
  induction x generalizing i with
  | nil => simp [List.getI]; rfl
  | cons a x ih =>
    cases i with
    | zero => simp [List.getI]
    | succ i => simpa [List.getI] using ih i

theorem nth_init (x : Word) (i : ℕ) :
    (Tape.mk₁ (x.map some)).nth (i : ℤ) = x[i]? := by
  simp [Tape.mk₁, Tape.mk₂, getI_map_some]

theorem iter_right_nth (T : Tape (Option Bool)) (n : ℕ) (i : ℤ) :
    ((Tape.move Dir.right)^[n] T).nth i = T.nth (i + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Tape.move_right_nth, ih]
    congr 1; push_cast; ring

theorem left_right_cancel (T : Tape (Option Bool)) (n : ℕ) :
    (Tape.move Dir.left)^[n] ((Tape.move Dir.right)^[n] T) = T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Tape.move_right_left, ih]

section
variable {s : ℕ} (M : Machine s) (w : Word) (ans : Bool)

abbrev PS := s + 2 * w.length + 2

def chk (i : ℕ) (hi : i ≤ w.length) : Fin (PS (s := s) w + 1) := ⟨i, by simp [PS]; omega⟩

theorem scan (x : Word) (T : Tape (Option Bool)) :
    ∀ i (hi : i ≤ w.length), (∀ j < i, x[j]? = w[j]?) → T = Tape.mk₁ (x.map some) →
      Nonempty (StateTransition.EvalsToInTime (TM0.step (patch M w ans))
        (⟨chk w 0 (Nat.zero_le _), T⟩ : Cfg (PS (s := s) w))
        (some ⟨chk w i hi, (Tape.move Dir.right)^[i] T⟩) i)
  | 0, hi, _, _ => ⟨StateTransition.EvalsToInTime.refl _ _⟩
  | i + 1, hi, hj, hT => by
    obtain ⟨h1⟩ := scan x T i (by omega) (fun j hj' => hj j (by omega)) hT
    refine ⟨mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ ?_)) (by omega)⟩
    have hhead : ((Tape.move Dir.right)^[i] T).head = w[i]? := by
      rw [Tape.move_right_n_head, hT, nth_init]; exact hj i (by omega)
    have h1 : i ≤ w.length := by omega
    have h2 : i < w.length := by omega
    simp only [TM0.step, patch, chk, h1, h2, hhead, dite_true, if_true, Option.map_some]
    simp [Function.iterate_succ_apply']

theorem rewind (T : Tape (Option Bool)) :
    ∀ j (hj : j ≤ w.length),
      Nonempty (StateTransition.EvalsToInTime (TM0.step (patch M w ans))
        (⟨⟨2 * w.length + 2 - j, by simp [PS]; omega⟩, T⟩ : Cfg (PS (s := s) w))
        (some ⟨⟨2 * w.length + 2, by simp [PS]⟩, (Tape.move Dir.left)^[j] T⟩) j)
  | 0, _ => ⟨StateTransition.EvalsToInTime.refl _ _⟩
  | j + 1, hj => by
    obtain ⟨h1⟩ := rewind (T.move Dir.left) j (by omega)
    refine ⟨mono (StateTransition.EvalsToInTime.trans _ 1 j _
      (⟨⟨2 * w.length + 2 - j, by simp [PS]; omega⟩, T.move Dir.left⟩ : Cfg (PS (s := s) w))
      _ (one _ _ _ ?_) ?_) (by omega)⟩
    · have h1 : ¬ (2 * w.length + 2 - (j + 1) ≤ w.length) := by omega
      have h2 : ¬ (2 * w.length + 2 - (j + 1) = w.length + 1) := by omega
      have h3 : 2 * w.length + 2 - (j + 1) < 2 * w.length + 2 := by omega
      simp only [TM0.step, patch, h1, h2, h3, dite_false, if_false, dite_true, Option.map_some]
      congr 2
      ext; simp; omega
    · simpa [Function.iterate_succ_apply] using h1

end

theorem time_le (c k n a : ℕ) (t : ℕ) (ht : t ≤ c * (n + 1) ^ k) :
    a + t ≤ (c + a) * (n + 1) ^ k := by
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos _)
  nlinarith

theorem outputs_mono {s : ℕ} {M : Machine s} {x out : Word} {t t' : ℕ}
    (h : OutputsWithin M x out t) (ht : t ≤ t') : OutputsWithin M x out t' := by
  obtain ⟨z, ⟨h1⟩, h2, h3⟩ := h
  exact ⟨z, ⟨mono h1 ht⟩, h2, h3⟩

theorem init_eq {s : ℕ} (w x : Word) :
    (TM0.init (x.map some) : Cfg (PS (s := s) w)) = ⟨chk w 0 (Nat.zero_le _), Tape.mk₁ (x.map some)⟩ :=
  rfl

theorem run_match {s : ℕ} (M : Machine s) (x : Word) (ans : Bool) :
    OutputsWithin (patch M x ans) x [ans] (x.length + 1) := by
  obtain ⟨h1⟩ := scan M x ans x (Tape.mk₁ (x.map some)) x.length le_rfl (fun j _ => rfl) rfl
  let T := (Tape.move Dir.right)^[x.length] (Tape.mk₁ (x.map some))
  have hhead : T.head = x[x.length]? := by
    simp only [T]; rw [Tape.move_right_n_head, nth_init]
  have hnone : x[x.length]? = none := by simp
  let z : Cfg (PS (s := s) x) := ⟨⟨x.length + 1, by simp [PS]; omega⟩, T.write (some ans)⟩
  have hs : TM0.step (patch M x ans) ⟨chk x x.length le_rfl, T⟩ = some z := by
    have e1 : x.length ≤ x.length := le_rfl
    have e2 : ¬ x.length < x.length := lt_irrefl _
    simp only [TM0.step, patch, chk, e1, e2, hhead, dite_true, if_true, if_false, Option.map_some, z]
  refine ⟨z, ⟨?_⟩, ?_, ?_⟩
  · rw [init_eq]
    exact mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ hs)) (by omega)
  · have e1 : ¬ (x.length + 1 ≤ x.length) := by omega
    simp only [TM0.step, patch, z, e1, dite_false, if_true, Option.map_none]
  · apply ListBlank.ext
    intro n
    rw [Tape.right₀_nth, Tape.write_nth]
    rcases n with _ | n
    · simp
    · have hn : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg hn]
      simp only [T]
      rw [iter_right_nth]
      have : ((n + 1 : ℕ) : ℤ) + (x.length : ℕ) = ((n + 1 + x.length : ℕ) : ℤ) := by push_cast; ring
      rw [this, nth_init]
      simp [List.getI]; rfl

theorem exists_mismatch (x w : Word) (hx : x ≠ w) : ∃ i, i ≤ w.length ∧ x[i]? ≠ w[i]? := by
  by_contra hc
  push_neg at hc
  apply hx
  apply List.ext_getElem?
  intro n
  by_cases hn : n ≤ w.length
  · exact hc n hn
  · have hw : w[n]? = none := by simp; omega
    have hxm : x[w.length]? = none := by rw [hc _ le_rfl]; simp
    have : x.length ≤ w.length := by simpa using hxm
    rw [hw]; simp; omega

theorem run_mismatch {s : ℕ} (M : Machine s) (w : Word) (ans : Bool) (x : Word) (hx : x ≠ w)
    (b : Bool) (t : ℕ) (hM : OutputsWithin M x [b] t) :
    OutputsWithin (patch M w ans) x [b] (2 * w.length + 1 + t) := by
  classical
  have hex := exists_mismatch x w hx
  let i := Nat.find hex
  have hi : i ≤ w.length ∧ x[i]? ≠ w[i]? := Nat.find_spec hex
  have hlt : ∀ j < i, x[j]? = w[j]? := by
    intro j hj
    have := Nat.find_min hex hj
    push_neg at this
    exact this (by omega)
  let T0 := Tape.mk₁ (x.map some)
  obtain ⟨h1⟩ := scan M w ans x T0 i hi.1 hlt rfl
  let T := (Tape.move Dir.right)^[i] T0
  have hhead : T.head = x[i]? := by
    simp only [T]; rw [Tape.move_right_n_head, nth_init]
  have hs : TM0.step (patch M w ans) ⟨chk w i hi.1, T⟩ =
      some ⟨⟨2 * w.length + 2 - i, by simp [PS]; omega⟩, T⟩ := by
    have e1 : i ≤ w.length := hi.1
    have e2 : ¬ (x[i]? = w[i]?) := hi.2
    simp only [TM0.step, patch, chk, e1, hhead, e2, dite_true, if_false, Option.map_some]
    have : Tape.write x[i]? T = T := by rw [← hhead]; exact Tape.write_self T
    rw [this]
  obtain ⟨h2⟩ := rewind M w ans T i hi.1
  have hback : (Tape.move Dir.left)^[i] T = T0 := left_right_cancel T0 i
  obtain ⟨z, ⟨⟨⟨n, hn⟩, hle⟩⟩, hhalt, hright⟩ := hM
  have h3 := lift_iter M w ans n (TM0.init (x.map some)) (some z) hn
  have e : liftC w.length (TM0.init (x.map some) : Cfg s) =
      (⟨⟨2 * w.length + 2, by simp [PS]⟩, T0⟩ : Cfg (PS (s := s) w)) := by
    simp only [liftC, TM0.init, T0]
    congr 1
    ext
    simp
  refine ⟨liftC w.length z, ⟨?_⟩, ?_, hright⟩
  · have h3' : StateTransition.EvalsToInTime (TM0.step (patch M w ans))
        (⟨⟨2 * w.length + 2, by simp [PS]⟩, T0⟩ : Cfg (PS (s := s) w)) (some (liftC w.length z)) t :=
      ⟨⟨n, by rw [← e]; exact h3⟩, hle⟩
    rw [hback] at h2
    rw [init_eq]
    exact mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _
      (StateTransition.EvalsToInTime.trans _ _ _ _ _ _
        (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ hs)) h2) h3') (by omega)
  · rw [lift_step, hhalt]; rfl


theorem patch_P (L : DecisionLanguage) (hL : L ∈ P) (w : Word) (L' : DecisionLanguage)
    (h : ∀ x, x ≠ w → (x ∈ L' ↔ x ∈ L)) : L' ∈ P := by
  classical
  obtain ⟨f, ⟨s, M, c, k, hrun⟩, hmem⟩ := hL
  let ans : Bool := decide (w ∈ L')
  let g : Word → Bool := fun x => if x = w then ans else f x
  refine ⟨g, ⟨PS (s := s) w, patch M w ans, c + (2 * w.length + 3), k, fun x => ?_⟩, fun x => ?_⟩
  · by_cases hx : x = w
    · subst hx
      have := run_match M x ans
      simp only [g, if_pos rfl]
      exact outputs_mono this (by
        have hpos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
        simp only [id]
        nlinarith)
    · have := run_mismatch M w ans x hx (f x) _ (hrun x)
      simp only [g, if_neg hx]
      exact outputs_mono this (by
        have hpos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
        simp only [id]
        nlinarith)
  · by_cases hx : x = w
    · subst hx; simp [g, ans]
    · simp only [g, if_neg hx]; rw [h x hx]; exact hmem x

theorem finite_patch : ∀ L₁ L₂ : PEqualBQP.UniformLanguages.DecisionLanguage, L₁ ∈ PEqualBQP.UniformLanguages.P → Set.Finite (((L₁ \ L₂) ⊔ (L₂ \ L₁) : PEqualBQP.UniformLanguages.DecisionLanguage) : Set PEqualBQP.UniformLanguages.Word) → L₂ ∈ PEqualBQP.UniformLanguages.P := by
  intro L₁ L₂ h1 hfin
  classical
  have key : ∀ S : Set PEqualBQP.UniformLanguages.Word, S.Finite →
      ∀ L' : PEqualBQP.UniformLanguages.DecisionLanguage,
        (∀ x, x ∉ S → (x ∈ L' ↔ x ∈ L₁)) → L' ∈ PEqualBQP.UniformLanguages.P := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro L' hL'
      have : L' = L₁ := Set.ext (fun x => hL' x (Set.notMem_empty x))
      subst this; exact h1
    | @insert a S ha hS ih =>
      intro L' hL'
      let L'' : PEqualBQP.UniformLanguages.DecisionLanguage :=
        (show Set PEqualBQP.UniformLanguages.Word from {x | if x = a then x ∈ L₁ else x ∈ L'})
      have hL'' : L'' ∈ PEqualBQP.UniformLanguages.P := by
        apply ih L''
        intro x hx
        by_cases hxa : x = a
        · subst hxa
          show (if x = x then x ∈ L₁ else x ∈ L') ↔ x ∈ L₁
          simp
        · show (if x = a then x ∈ L₁ else x ∈ L') ↔ x ∈ L₁
          rw [if_neg hxa]
          exact hL' x (by simp [hxa, hx])
      refine patch_P L'' hL'' a L' (fun x hxa => ?_)
      show x ∈ L' ↔ (if x = a then x ∈ L₁ else x ∈ L')
      rw [if_neg hxa]
  apply key _ hfin L₂
  intro x hx
  have h' : ¬ ((x ∈ L₁ ∧ x ∉ L₂) ∨ (x ∈ L₂ ∧ x ∉ L₁)) := hx
  tauto


def constM (ans : Bool) : Machine 1 := fun q a =>
  if q.val = 0 then
    match a with
    | some _ => some (0, .move .right)
    | none => some (1, .write (some ans))
  else none

theorem const_scan (ans : Bool) (x : Word) :
    ∀ i, i ≤ x.length →
      Nonempty (StateTransition.EvalsToInTime (TM0.step (constM ans))
        (TM0.init (x.map some) : Cfg 1)
        (some ⟨0, (Tape.move Dir.right)^[i] (Tape.mk₁ (x.map some))⟩) i)
  | 0, _ => ⟨StateTransition.EvalsToInTime.refl _ _⟩
  | i + 1, hi => by
    obtain ⟨h1⟩ := const_scan ans x i (by omega)
    refine ⟨mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ ?_)) (by omega)⟩
    have hhead : ((Tape.move Dir.right)^[i] (Tape.mk₁ (x.map some))).head = some x[i] := by
      rw [Tape.move_right_n_head, nth_init]; simp
    simp only [TM0.step, constM, hhead]
    simp [Function.iterate_succ_apply']

theorem const_run (ans : Bool) (x : Word) : OutputsWithin (constM ans) x [ans] (x.length + 1) := by
  obtain ⟨h1⟩ := const_scan ans x x.length le_rfl
  let T := (Tape.move Dir.right)^[x.length] (Tape.mk₁ (x.map some))
  have hhead : T.head = none := by
    simp only [T]; rw [Tape.move_right_n_head, nth_init]; simp
  let z : Cfg 1 := ⟨1, T.write (some ans)⟩
  have hs : TM0.step (constM ans) ⟨0, T⟩ = some z := by
    simp only [TM0.step, constM, hhead]; rfl
  refine ⟨z, ⟨mono (StateTransition.EvalsToInTime.trans _ _ _ _ _ _ h1 (one _ _ _ hs)) (by omega)⟩, ?_, ?_⟩
  · rfl
  · apply ListBlank.ext
    intro n
    rw [Tape.right₀_nth, Tape.write_nth]
    rcases n with _ | n
    · simp
    · have hn : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg hn]
      simp only [T]
      rw [iter_right_nth]
      have : ((n + 1 : ℕ) : ℤ) + (x.length : ℕ) = ((n + 1 + x.length : ℕ) : ℤ) := by push_cast; ring
      rw [this, nth_init]
      simp [List.getI]; rfl

theorem const_P (ans : Bool) (L : DecisionLanguage) (h : ∀ x, x ∈ L ↔ ans = true) : L ∈ P := by
  refine ⟨fun _ => ans, ⟨1, constM ans, 2, 1, fun x => outputs_mono (const_run ans x) ?_⟩, h⟩
  simp only [id, pow_one]; omega

end PEqualBQP.Outside.L_end_24

theorem PEqualBQP.Outside.L_end_24 : ((∅ : Set PEqualBQP.UniformLanguages.Word) ∈ PEqualBQP.UniformLanguages.P ∧ (∅ : Set PEqualBQP.UniformLanguages.Word) ∈ PEqualBQP.UniformLanguages.BQP) ∧ ((Set.univ : Set PEqualBQP.UniformLanguages.Word) ∈ PEqualBQP.UniformLanguages.P ∧ (Set.univ : Set PEqualBQP.UniformLanguages.Word) ∈ PEqualBQP.UniformLanguages.BQP) ∧ ∀ L : PEqualBQP.UniformLanguages.DecisionLanguage, Set.Finite (L : Set PEqualBQP.UniformLanguages.Word) → L ∈ PEqualBQP.UniformLanguages.P ∧ L ∈ PEqualBQP.UniformLanguages.BQP := by
  have incl := PEqualBQP.Outside.L_end_24.PB.Lang.inclusion
  have h0 : (∅ : Set PEqualBQP.UniformLanguages.Word) ∈ PEqualBQP.UniformLanguages.P :=
    PEqualBQP.Outside.L_end_24.const_P false _ (fun x => by simp only [Bool.false_eq_true, iff_false]; exact Set.notMem_empty x)
  have h1 : (Set.univ : Set PEqualBQP.UniformLanguages.Word) ∈ PEqualBQP.UniformLanguages.P :=
    PEqualBQP.Outside.L_end_24.const_P true _ (fun x => by simp only [iff_true]; exact Set.mem_univ x)
  refine ⟨⟨h0, incl h0⟩, ⟨h1, incl h1⟩, fun L hL => ?_⟩
  have hP : L ∈ PEqualBQP.UniformLanguages.P := by
    apply PEqualBQP.Outside.L_end_24.finite_patch (∅ : Set PEqualBQP.UniformLanguages.Word) L h0
    apply hL.subset
    intro x hx
    rcases hx with ⟨hx1, _⟩ | ⟨hx1, _⟩
    · exact absurd hx1 (Set.notMem_empty x)
    · exact hx1
  exact ⟨hP, incl hP⟩
