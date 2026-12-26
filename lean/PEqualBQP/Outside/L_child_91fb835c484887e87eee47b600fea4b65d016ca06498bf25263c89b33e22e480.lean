import PEqualBQP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace PEqualBQP.Outside.L_child_91fb835c484887e87eee47b600fea4b65d016ca06498bf25263c89b33e22e480
namespace Phase1
open PEqualBQP PEqualBQP.UniformLanguages Turing
open List renaming length_append -> lA, length_cons -> lK, length_replicate -> lP, length_reverse -> lRv, flatMap_cons -> fC, flatMap_nil -> fN, flatMap_append -> fA, singleton_append -> sA, append_assoc -> aA, append_nil -> aN, cons_append -> cAp, reverse_cons -> rC, reverse_append -> rA, reverse_reverse -> rR, reverse_singleton -> rSg, nil_append -> nA, replicate_succ -> rpS, length_nil -> lN, getElem_map -> gM, getElem_range -> gR, getElem_reverse -> gRv, length_map -> lM, length_range -> lRg, map_cons -> mCs, map_nil -> mNl, map_append -> mAp, map_reverse -> mRv, range_succ -> rgS, mem_cons -> mCn, mem_reverse -> mRv', mem_map -> mMp, mem_append_left -> mAL, mem_append_right -> mAR, mem_cons_self -> mCS, mem_cons_of_mem -> mCM
open Function renaming iterate_succ_apply -> itS, iterate_succ_apply' -> itS', iterate_add_apply -> itA, iterate_zero_apply -> itZ
open Nat renaming pow_le_pow_left -> pL, pow_le_pow_right -> pR', one_le_pow -> oP, sub_sub -> sSb, succ_pos -> sPs, mul_le_mul_left -> mLL, add_mul -> nAM, mul_le_mul -> nMM, add_le_add -> nAA, zero_le -> nZL, sub_self -> nSS, sub_zero -> nSZ, add_zero -> nAZ, add_assoc -> nAs, le_add_left -> nLAL, le_add_right -> nLAR
open TM0 renaming init -> tI, step -> tS
open Option renaming map_eq_some_iff -> mES, map_eq_none_iff -> mEN
open Tape renaming write_nth -> wN, move_left_nth -> mLN, move_right_nth -> mRN, write_self -> wS, mk'_nth_nat -> mNN
open ListBlank renaming nth_mk -> nMk, cons_head_tail -> cHT
namespace SizeBd
abbrev Cfg(s:ℕ):=TM0.Cfg (Option Bool) (Fin (s+1))
abbrev tick{s:ℕ}(M:Machine s)(v:Option (Cfg s)):=v.bind (tS M)
def cF(T:Tape (Option Bool))(n:ℕ):Prop:= ∀i:ℕ,n<=i->T.nth (i:ℤ)=none
lemma adv{s:ℕ}(M:Machine s)(u v:Cfg s)(n:ℕ)(h:tS M u=some v)(hc:cF u.Tape n):cF v.Tape (n+1):=by
 simp only[tS,mES] at h
 rcases h with ⟨⟨r,act⟩,hm,rfl⟩
 intro i hi
 cases act with
 | write a=>
  change (u.Tape.write a).nth (i:ℤ)=none;rw[wN,ite_eq_right (by omega)]
  exact hc i (by omega)
 | move d=>
  change (u.Tape.move d).nth (i:ℤ)=none
  cases d with
  | left=>
   rw[mLN,show (i:ℤ)-1=((i-1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
  | right=>
   rw[mRN,show (i:ℤ)+1=((i+1:ℕ):ℤ) by omega]
   exact hc _ (by omega)
lemma eA{s:ℕ}(M:Machine s)(w:Word)(k:ℕ)(z:Cfg s)(h:(tick M)^[k] (some (tI (w.map some)))=some z):cF z.Tape (w.length+k):=by
 induction k generalizing z with
 | zero=>
  simp only[itZ,Option.some.injEq] at h;subst z;intro i hi;change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (w.map some))).nth (i:ℤ)=none;rw[mNN,nMk];exact List.getI_eq_default _ (by simpa using hi)
 | succ k ih=>
  rw[itS'] at h
  cases ht:(tick M)^[k] (some (tI (w.map some))) with
  | none=>
   rw[ht] at h;change (none:Option (Cfg s))=some z at h
   cases h
  | some u=>
   rw[ht] at h;exact adv M u z (w.length+k) h (ih u ht)
lemma oBd{s:ℕ}(M:Machine s)(w v:Word)(t:ℕ)(h:OutputsWithin M w v t):v.length<=w.length+t:=by
 rcases h with ⟨z,⟨⟨⟨k,he⟩,hle⟩⟩,_,hr⟩
 change k<=t at hle
 by_contra! hgt
 have hm:w.length+t<(v.map some).length:=by simpa using hgt
 have hb:=eA M w k z he (w.length+t) (by omega)
 rw[←Tape.right₀_nth,hr,nMk,List.getI_eq_getElem _ hm,gM] at hb
 cases hb
lemma hdr{G:ℕ->Type}{n:ℕ}(C:Program G n)(encode:∀{w},G w->Word):C.ancillas+C.gates.length+C.output.val+3<=(C.code encode).length:=by simp only[Program.code,field,lA,lP,lK,lN];omega
lemma cSz{G:ℕ->Type}{s n c k:ℕ}(M:Machine s)(C:Program G n)(encode:∀{w},G w->Word)(h:OutputsWithin M (List.replicate n true) (C.code encode) (c*(n+1)^k)):n+C.ancillas+C.gates.length<=(c+2)*(n+1)^(max 1 k):=by
 have hcd:=hdr C encode;have hln:=oBd M _ _ _ h;rw[lP] at hln;have hp:0<n+1:=sPs _;have h1:n+1<=(n+1)^(max 1 k):=by
  simpa only[pow_one] using (pR' hp (le_max_left 1 k))
 have hk:=mLL c (pR' hp (le_max_right 1 k));rw[nAM];omega
theorem uniform_polySize{G:ℕ->Type}(F:∀n,Program G n)(encode:∀{w},G w->Word)(h:Uniform F encode):PolySize F:=by
 obtain ⟨s,M,c,k,run⟩:=h
 refine ⟨c+2,max 1 k,fun n=>?_⟩
 apply cSz M (F n) encode;simpa only[lP] using run n
end SizeBd
namespace Lang
abbrev Env:=List ℕ
def read(i:ℕ)(v:Env):ℕ:=v[i]?.getD 0
inductive Num:(Env->ℕ)->Prop
 | const (a:ℕ):Num (fun _=>a)
 | var (i:ℕ):Num (read i)
 | add {f g}:Num f->Num g->Num (fun v=>f v+g v)
 | sub {f g}:Num f->Num g->Num (fun v=>f v-g v)
 | mul {f g}:Num f->Num g->Num (fun v=>f v*g v)
 | div2 {f}:Num f->Num (fun v=>f v/2)
 | cond {a b f g}:Num a->Num b->Num f->Num g->Num (fun v=>if a v<b v then f v else g v)
inductive Print:(Env->Word)->Prop
 | fieldOf {f}:Num f->Print (fun v=>field (f v))
 | nil:Print (fun _=>[])
 | append {f g}:Print f->Print g->Print (fun v=>f v++g v)
 | loop {f g}:Num f->Print g->Print (fun v=>(List.range (f v)).reverse.flatMap (fun i=>g (i::v)))
theorem Num.pow{f}(hf:Num f)(k:ℕ):Num (fun v=>f v^k):=by
 induction k with
 | zero=>simpa using (Num.const 1)
 | succ k ih=>simp only[pow_succ];exact ih.mul hf
theorem Num.iteEq{a b f g}(ha:Num a)(hb:Num b)(hf:Num f)(hg:Num g):Num (fun v=>if a v=b v then f v else g v):=by
 convert Num.cond ha hb hg (Num.cond hb ha hg hf) using 1
 funext v
 split_ifs <;> first | rfl | omega
lemma read_tail(i:ℕ)(v:Env):read i v.tail=read (i+1) v:=by
 cases v <;> rfl
theorem Num.comp{f}(hf:Num f)(p:Env->Env)(hp:∀i,Num (fun v=>read i (p v))):Num (fun v=>f (p v)):=by
 induction hf with
 | const a=>exact Num.const a
 | var i=>exact hp i
 | add _ _ i j=>exact i.add j
 | mul _ _ i j=>exact i.mul j
 | sub _ _ i j=>exact i.sub j
 | div2 _ i=>exact i.div2
 | cond _ _ _ _ i j k l=>exact Num.cond i j k l
theorem Num.lift{f}(hf:Num f):Num (fun v=>f v.tail):=by apply hf.comp List.tail;intro i;simp only[read_tail];exact Num.var _
theorem Print.comp{f}(hf:Print f)(p:Env->Env)(hp:∀i,Num (fun v=>read i (p v))):Print (fun v=>f (p v)):=by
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
theorem flip_range(n:ℕ):(List.range n).reverse.map (fun i=>n-1-i)=List.range n:=by
 apply List.ext_getElem
 ·simp
 intro i hi hi';simp only[lM,lRv,lRg] at hi hi';simp only[gM,gRv,gR,lRg];omega
theorem Print.loopFwd{f g}(hf:Num f)(hg:Print g):Print (fun v=>(List.range (f v)).flatMap (fun i=>g (i::v))):=by
 let p:=fun v:Env=>(f v.tail-1-read 0 v)::v.tail
 have hp:∀i,Num (fun v=>read i (p v)):=by
  intro i
  cases i with
  | zero=>exact (hf.lift.sub (Num.const 1)).sub (Num.var 0)
  | succ i=>exact (Num.var i).lift
 convert Print.loop hf (hg.comp p hp) using 1
 funext v
 conv=>lhs;rw[←flip_range (f v),List.flatMap_map]
 rfl
theorem Num.iteLe{a b f g}(ha:Num a)(hb:Num b)(hf:Num f)(hg:Num g):Num (fun v=>if a v<=b v then f v else g v):=by convert Num.cond hb ha hg hf using 1;funext v;split_ifs <;> first | rfl | omega
theorem Num.mod2{f}(hf:Num f):Num (fun v=>f v % 2):=by convert hf.sub ((Num.const 2).mul hf.div2) using 1;funext v;omega
theorem Print.lift{f}(hf:Print f):Print (fun v=>f v.tail):=hf.comp List.tail (fun i=>by simp only[read_tail];exact Num.var _)
theorem Print.cond{a b f g}(ha:Num a)(hb:Num b)(hf:Print f)(hg:Print g):Print (fun v=>if a v<b v then f v else g v):=by convert (Print.loop (Num.cond ha hb (.const 1) (.const 0)) hf.lift).append (Print.loop (Num.cond ha hb (.const 0) (.const 1)) hg.lift) using 1;funext v;split_ifs <;> simp
end Lang
private abbrev F:=field
private abbrev W:=Word
private abbrev Mc:=Machine
private abbrev OB:=Option Bool
private lemma F0:F 0=[false]:=rfl
private lemma F1(n:ℕ):F (n+1)=true::F n:=rfl
private lemma FL(n:ℕ):(F n).length=n+1:=by simp[F,field]
namespace BT
abbrev Cfg(s:ℕ):=TM0.Cfg (OB) (Fin (s+1))
abbrev tick{s:ℕ}(M:Mc s)(v:Option (Cfg s)):=v.bind (tS M)
def inl{s:ℕ}(r:ℕ)(q:Fin (s+1)):Fin (s+r+1+1):=⟨q.val,by omega⟩
def inr(s:ℕ){r:ℕ}(q:Fin (r+1)):Fin (s+r+1+1):=⟨s+1+q.val,by omega⟩
def lC{a b:ℕ}(f:Fin (a+1)->Fin (b+1))(z:Cfg a):Cfg b:=⟨f z.q,z.Tape⟩
def join{s r:ℕ}(M:Mc s)(N:Mc r):Mc (s+r+1):=fun q a=>
 if h:q.val<s+1 then
  match M ⟨q.val,h⟩ a with
  | some (j,u)=>some (inl r j,u)
  | none=>some (inr s (0:Fin (r+1)),.write a)
 else (N ⟨q.val-(s+1),by omega⟩ a).map (fun ju=>(inr s ju.1,ju.2))
lemma sim{a b:ℕ}(M:Mc a)(P:Mc b)(f:Fin (a+1)->Fin (b+1))(h:∀q c j u,M q c=some (j,u)->P (f q) c=some (f j,u))(x y:Cfg a)(k:ℕ)(he:(tick M)^[k] (some x)=some y):(tick P)^[k] (some (lC f x))=some (lC f y):=by
 induction k generalizing y with
 | zero=>
  simp only[itZ,Option.some.injEq] at he ⊢;rw[he]
 | succ k ih=>
  rw[itS'] at he ⊢
  cases hw:(tick M)^[k] (some x) with
  | none=>rw[hw] at he;change (none:Option (Cfg a))=some y at he;cases he
  | some z=>
   rw[hw] at he;rw[ih z hw];change tS M z=some y at he;simp only[tS,mES] at he
   rcases he with ⟨⟨j,u⟩,hh,rfl⟩
   change (P (f z.q) z.Tape.head).map _=_;rw[h _ _ _ _ hh]
   cases u <;> rfl
lemma rS{s r:ℕ}(M:Mc s)(N:Mc r)(q:Fin (r+1))(c):join M N (inr s q) c=(N q c).map (fun ju=>(inr s ju.1,ju.2)):=by
 have ha:¬(inr s q).val<s+1:=by simp only[inr];omega
 simp only[join,dite_eq_right ha];have hq:(⟨(inr s q).val-(s+1),by simp only[inr];omega⟩:Fin (r+1))=q:=by
  apply Fin.ext;simp only[inr];omega
 rw[hq]
def Clean{s:ℕ}(M:Mc s)(x y:W)(t:ℕ):Prop:= ∃(k:ℕ) (z:Cfg s),k<=t/\(tick M)^[k] (some (tI (x.map some)))=some z/\ tS M z=none/\z.Tape=Tape.mk₁ (y.map some)
lemma bC{s r:ℕ}(M:Mc s)(N:Mc r)(x y z:W)(i j t:ℕ)(h:Clean M x y i)(g:Clean N y z j)(ht:j+(i+1)<=t):Clean (join M N) x z t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h;obtain ⟨l,v,hl,hr,hn,hz⟩:=g;have h1:=sim M (join M N) (inl r) (fun q c j u h=>by simp[join,inl,q.isLt,h]) _ _ _ he
 have h2:tick (join M N) (some (lC (inl r) u))=some (lC (inr s) (tI (y.map some):Cfg r)):=by
  have hu:M u.q u.Tape.head=none:=by simpa only[tS,mEN] using hh
  have hw:join M N (inl r u.q) u.Tape.head=some (inr s (0:Fin (r+1)),.write u.Tape.head):=by simp[join,inl,u.q.isLt,hu]
  change (join M N (inl r u.q) u.Tape.head).map _=_;rw[hw];change some (⟨inr s (0:Fin (r+1)),u.Tape.write u.Tape.head⟩:Cfg (s+r+1))=_;rw[wS,hy];rfl
 have h3:=sim N (join M N) (inr s) (fun q c a d hstep=>by rw[rS,hstep];rfl) (tI (y.map some)) v l hr
 refine ⟨l+(k+1),lC (inr s) v,by omega,?_,?_,hz⟩
 ·change (tick (join M N))^[l+(k+1)] (some (lC (inl r) (tI (x.map some):Cfg s)))=_
  rw[itA,itS' _ k,h1,h2,h3]
 ·have hnv:N v.q v.Tape.head=none:=by simpa only[tS,mEN] using hn
  change (join M N (inr s v.q) v.Tape.head).map _=none;rw[rS,hnv];rfl
def PC{ι:Type}(x y:ι->W):Prop:= ∃(s:ℕ) (M:Mc s) (a p:ℕ),∀i,Clean M (x i) (y i) (a*((x i).length+1)^p)
lemma fgt{s:ℕ}{M:Mc s}{x y:W}{t:ℕ}(h:Clean M x y t):OutputsWithin M x y t:=by
 obtain ⟨k,u,hk,he,hh,hy⟩:=h
 refine ⟨u,⟨⟨⟨k,he⟩,hk⟩⟩,hh,?_⟩
 rw[hy];exact Tape.mk'_right₀ _ _
lemma clk{s:ℕ}{M:Mc s}{x y:W}(a p b q:ℕ)(h:Clean M x y (a*(x.length+1)^p)):b*(y.length+1)^q+(a*(x.length+1)^p+1)<=((a+1)+b*(a+1)^q)*(x.length+1)^(p+(p+1)*q):=by
 let u:=x.length+1;have hu:1<=u:=sPs _;have ha:y.length+1<=(a+1)*u^(p+1):= le_trans (Nat.succ_le_succ (SizeBd.oBd M _ _ _ (fgt h))) (by have hp:1<=u^p:=oP _ _ hu;have h1:u^p<=u^(p+1):=(by rw[pow_succ];exact Nat.le_mul_of_pos_right _ hu);have h2:u<=u^(p+1):=(by rw[pow_succ];exact Nat.le_mul_of_pos_left _ hp);have h3:=mLL a h1;rw[nAM,one_mul];dsimp only[u] at *;omega)
 have hM:a*u^p+1<=(a+1)*u^(p+(p+1)*q):=by
  calc
   _<=(a+1)*u^p:=by
    rw[nAM,one_mul];exact Nat.add_le_add_left (oP _ _ hu) _
   _<=_:=mLL _ (pR' hu (nLAR _ _))
 have hN:b*(y.length+1)^q<=(b*(a+1)^q)*u^(p+(p+1)*q):=by
  calc
   _<=b*((a+1)*u^(p+1))^q:=mLL _ (pL ha _)
   _=(b*(a+1)^q)*u^((p+1)*q):=by rw[mul_pow,pow_mul,mul_assoc]
   _<=_:=mLL _ (pR' hu (nLAL _ _))
 rw[nAM,Nat.add_comm _ (a*_+1)];exact nAA hM hN
lemma seqC{ι:Type}{x y z:ι->W}(h:PC x y)(g:PC y z):PC x z:=by
 obtain ⟨s,M,a,p,run⟩:=h;obtain ⟨r,N,b,q,run'⟩:=g
 refine ⟨s+r+1,join M N,(a+1)+b*(a+1)^q,p+(p+1)*q,fun i=>?_⟩
 exact bC M N _ _ _ _ _ _ (run i) (run' i) (clk a p b q (run i))
end BT
namespace UG
abbrev Store:=Tape (OB)
def right(l r:W):Store:=Tape.mk₂ (l.map some) (r.map some)
def left(l r:W):Store:= ⟨(ListBlank.mk (l.map some)).head,(ListBlank.mk (l.map some)).tail,ListBlank.mk (r.map some)⟩
lemma tL(l r:W):(right l r).move .left=left l r:=by simp only[right,left,Tape.mk₂,Tape.move,Tape.mk',cHT]
lemma tR(l r:W):(left l r).move .right=right l r:=by rw[←tL,Tape.move_left_right]
end UG
namespace Rg
open BT
open UG (right left tL tR)
variable {s:ℕ}
def R(q:Fin (s+1))(l r:W):Cfg s:=⟨q,right l r⟩
def L(q:Fin (s+1))(l r:W):Cfg s:=⟨q,left l r⟩
def run(M:Mc s)(x y:Cfg s)(k:ℕ):Prop:= (tick M)^[k] (some x)=some y
lemma chain{M:Mc s}{x y z:Cfg s}{i j:ℕ}(f:run M x y i)(g:run M y z j):run M x z (i+j):=by unfold run at*;rw[Nat.add_comm,itA,f,g]
lemma moveL{M:Mc s}{q q':Fin (s+1)}(l r:W)(h:M q (right l r).head=some (q',.move .left)):run M (R q l r) (L q' l r) 1:=by change (M q (right l r).head).map _=_;rw[h];change some (⟨q',(right l r).move .left⟩:Cfg s)=_;rw[tL];rfl
lemma moveR{M:Mc s}{q q':Fin (s+1)}(l r:W)(h:M q (left l r).head=some (q',.move .right)):run M (L q l r) (R q' l r) 1:=by change (M q (left l r).head).map _=_;rw[h];change some (⟨q',(left l r).move .right⟩:Cfg s)=_;rw[tR];rfl
def emb(i:ℕ)(q:Fin (s+1)):Fin (i+s+1):=⟨i+q.val,by omega⟩
def seek(i:ℕ)(M:Mc s):Mc (i+s):=fun q a=>
 if h:q.val< i then
  if a=some false then some (⟨q.val+1,by omega⟩,.move .right)
  else some (q,.move .right)
 else (M ⟨q.val-i,by omega⟩ a).map (fun p=>(emb i p.1,p.2))
lemma sS(i:ℕ)(M:Mc s)(q:Fin (s+1))(a:OB):seek i M (emb i q) a=(M q a).map (fun p=>(emb i p.1,p.2)):=by
 have h:¬(emb i q).val< i:=by simp only[emb];omega
 simp only[seek,dite_eq_right h];have e:(⟨(emb i q).val-i,by simp only[emb];omega⟩:Fin (s+1))=q:=by
  apply Fin.ext;simp only[emb];omega
 rw[e]
def cA(s i j:ℕ)(h:j<=i):Fin (i+s+1):=⟨j,by omega⟩
lemma crS(M:Mc s)(i j:ℕ)(hj:j< i)(n:ℕ)(l r:W):run (seek i M) (R (cA s i j hj.le) l (F n++r)) (R (cA s i (j+1) hj) ((F n).reverse++l) r) (F n).length:=by
 induction n generalizing l with
 | zero=>
  have hs:seek i M (cA s i j hj.le) (some false)= some (cA s i (j+1) hj,.move .right):=by
   simp[seek,cA,hj]
  change (seek i M (cA s i j hj.le) (some false)).map _=_;rw[hs];rfl
 | succ n ih=>
  have hs:seek i M (cA s i j hj.le) (some true)= some (cA s i j hj.le,.move .right):=by
   simp[seek,cA,hj]
  have h:run (seek i M) (R (cA s i j hj.le) l (true::(F n++r))) (R (cA s i j hj.le) (true::l) (F n++r)) 1:=by
   change (seek i M (cA s i j hj.le) (some true)).map _=_;rw[hs];rfl
  have he:=F1 n;rw[he,cAp,rC,aA,sA,lK,Nat.add_comm (F n).length 1];exact chain h (ih (true::l))
lemma sF(M:Mc s)(i:ℕ)(xs:List ℕ)(j:ℕ)(hj:j+xs.length=i)(l r:W):run (seek i M) (R (cA s i j (by omega)) l (xs.flatMap F++r)) (R (emb i (0:Fin (s+1))) ((xs.flatMap F).reverse++l) r) (xs.flatMap F).length:=by
 induction xs generalizing j l with
 | nil=>
  simp only[lN,nAZ] at hj;subst j;rfl
 | cons n xs ih=>
  rw[lK] at hj;have h₁:=crS M i j (by omega) n l (xs.flatMap F++r)
  have h₂:=ih (j+1) (by omega) ((F n).reverse++l)
  rw[fC,aA,rA,aA,lA];exact chain h₁ h₂
lemma sC(i:ℕ)(M:Mc s)(xs:List ℕ)(hx:xs.length=i)(r y:W)(t k:ℕ)(z:Cfg s)(h:run M (R 0 (xs.flatMap F).reverse r) z k)(hh:tS M z=none)(hy:z.Tape=Tape.mk₁ (y.map some))(ht:(xs.flatMap F).length+k<=t):Clean (seek i M) (xs.flatMap F++r) y t:=by
 have h₀:=sF M i xs 0 (by omega) [] r
 rw[aN] at h₀;have h₁:=sim M (seek i M) (emb i) (by
  intro q a j u hu;rw[sS,hu];rfl) _ _ _ h
 have h₂:run (seek i M) (R (emb i (0:Fin (s+1))) (xs.flatMap F).reverse r) (lC (emb i) z) k:=h₁
 refine ⟨_,lC (emb i) z,ht,chain h₀ h₂,?_,hy⟩
 have hn:M z.q z.Tape.head=none:=by
  simpa only[tS,mEN] using hh
 change (seek i M (emb i z.q) z.Tape.head).map _=none;rw[sS,hn];rfl
def cry(b:Bool):Fin 6:=if b then 2 else 1
def rly(b:Bool):Fin 6:=if b then 4 else 3
def push(b:Bool):Mc 5:=fun q a=>
 match q.val with
 | 0=>some (cry b,.move .left)
 | 1=>some (match a with | none=>5 | some d=>rly d,.write (some false))
 | 2=>some (match a with | none=>5 | some d=>rly d,.write (some true))
 | 3=>some (1,.move .left)
 | 4=>some (2,.move .left)
 | _=>none
lemma cR(b d:Bool)(l r:W):run (push b) (L (cry d) l r) (R 5 [] (l.reverse++d::r)) (2*l.length+1):=by
 induction l generalizing d r with
 | nil=>cases d <;> rfl
 | cons a l ih=>
  have h:run (push b) (L (cry d) (a::l) r) (L (cry a) l (d::r)) 2:=by
   cases a <;> cases d <;> rfl
  rw[rC,aA,sA,lK,show 2*(l.length+1)+1=2+(2*l.length+1) by omega]
  exact chain h (ih a (d::r))
lemma pR(b:Bool)(p r:W):run (push b) (R 0 p.reverse r) (R 5 [] (p++b::r)) (2*p.length+2):=by
 have h:run (push b) (R 0 p.reverse r) (L (cry b) p.reverse r) 1:= moveL _ _ rfl;have h':=cR b b p.reverse r;rw[rR,lRv] at h';rw[show 2*p.length+2=1+(2*p.length+1) by omega]
 exact chain h h'
def pop(kz:Bool):Mc 9:=fun q a=>
 match q.val with
 | 0=>if kz && decide (a=some false) then some (9,.move .left)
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
lemma pull(z b:Bool)(l r:W):run (pop z) (R 8 l (b::r)) (R 7 [] (l.reverse++r)) (4*l.length+4):=by
 induction l generalizing b r with
 | nil=>
  have he:ListBlank.mk [none]=ListBlank.mk ([]:List (OB)):= Quotient.sound (show BlankRel [none] ([]:List (OB)) from Or.inr ⟨1,rfl⟩)
  have h₀:run (pop z) (R 8 [] (b::r)) (L 1 [] (b::r)) 1:=moveL _ _ rfl;have h₁:run (pop z) (L 1 [] (b::r)) (R 5 [] (b::r)) 1:=moveR _ _ rfl;have h₂:run (pop z) (R 5 [] (b::r)) (R 7 [] r) 2:=by
   change some (⟨7,Tape.mk' (ListBlank.mk [none]) (ListBlank.mk (r.map some))⟩:Cfg 9)=_;rw[he];rfl
  exact chain (i:=2) (j:=2) (chain (i:=1) (j:=1) h₀ h₁) h₂
 | cons a l ih=>
  have h:run (pop z) (R 8 (a::l) (b::r)) (R 8 l (a::a::r)) 4:=by
   cases a <;> rfl
  rw[rC,aA,sA,lK,show 4*(l.length+1)+4=4+(4*l.length+4) by omega]
  exact chain h (ih a (a::r))
lemma oR(z b:Bool)(p r:W)(h:z=false\/b=true):run (pop z) (R 0 p.reverse (b::r)) (R 7 [] (p++r)) (4*p.length+4):=by
 have e:tick (pop z) (some (R 0 p.reverse (b::r)))= tick (pop z) (some (R 8 p.reverse (b::r))):=by
  rcases h with rfl | rfl
  ·rfl
  ·cases z <;> rfl
 have hr:=pull z b p.reverse r;rw[rR,lRv] at hr;unfold run at hr ⊢;rw[itS] at hr ⊢;rw[e,hr]
lemma back(l r:W):run (pop true) (L 9 l r) (R 7 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run (pop true) (L 9 (b::l) r) (L 9 l (b::r)) 1:=rfl;rw[rC,aA,sA,lK,show l.length+1+1=1+(l.length+1) by omega]
  exact chain h (ih (b::r))
lemma kR(p r:W):run (pop true) (R 0 p.reverse (false::r)) (R 7 [] (p++false::r)) (p.length+2):=by
 have h:run (pop true) (R 0 p.reverse (false::r)) (L 9 p.reverse (false::r)) 1:= moveL _ _ rfl;have h':=back p.reverse (false::r);rw[rR,lRv] at h';rw[show p.length+2=1+(p.length+1) by omega]
 exact chain h h'
section R1
variable {ι:Type}(i:ℕ)(xs:ι->List ℕ)(hx:∀j,(xs j).length=i)
include hx
lemma insAt(b:Bool)(r:ι->W):PC (fun j=>(xs j).flatMap F++r j) (fun j=>(xs j).flatMap F++b::r j):= ⟨i+5,seek i (push b),3,1,fun j=>sC i (push b) (xs j) (hx j) (r j) _ _ _ _ (pR b ((xs j).flatMap F) (r j)) rfl rfl (by rw[pow_one,lA];omega)⟩
lemma delAt(b:ι->Bool)(r:ι->W):PC (fun j=>(xs j).flatMap F++b j::r j) (fun j=>(xs j).flatMap F++r j):= ⟨i+9,seek i (pop false),5,1,fun j=>sC i (pop false) (xs j) (hx j) (b j::r j) _ _ _ _ (oR false (b j) ((xs j).flatMap F) (r j) (Or.inl rfl)) rfl rfl (by rw[pow_one,lA];omega)⟩
lemma incr(m:ι->ℕ)(r:ι->W):PC (fun j=>(xs j).flatMap F++(F (m j)++r j)) (fun j=>(xs j).flatMap F++(F (m j+1)++r j)):=by simpa only[F1,cAp] using insAt i xs hx true (fun j=>F (m j)++r j)
lemma decr(m:ι->ℕ)(r:ι->W):PC (fun j=>(xs j).flatMap F++(F (m j)++r j)) (fun j=>(xs j).flatMap F++(F (m j-1)++r j)):= ⟨i+9,seek i (pop true),5,1,fun j=>by
  dsimp only;rw[pow_one,lA];generalize m j=n;cases n with
  | zero=>exact sC i (pop true) (xs j) (hx j) (false::r j) _ _ _ _ (kR ((xs j).flatMap F) (r j)) rfl rfl (by omega)
  | succ m'=>rw[F1,cAp,Nat.add_sub_cancel];exact sC i (pop true) (xs j) (hx j) (true::(F m'++r j)) _ _ _ _ (oR true true ((xs j).flatMap F) (F m'++r j) (Or.inr rfl)) rfl rfl (by omega)⟩
end R1
end Rg
namespace Lp
open BT
def loop{s:ℕ}(M:Mc s):Mc (s+1):=fun q a=>
 Fin.cases (if a=some true then some ((0:Fin (s+1)).succ,.write a) else none) (fun r=>
   match M r a with
   | some (j,u)=>some (j.succ,u)
   | none=>some (0,.write a)) q
def st(s:ℕ)(x:W):Cfg (s+1):=tI (x.map some)
lemma gF{s:ℕ}(M:Mc s)(x:W)(h:x.head?≠some true):tS (loop M) (st s x)=none:=by
 cases x with
 | nil=>rfl
 | cons b x=>
  cases b with
  | false=>rfl
  | true=>exact (h rfl).elim
lemma ent{s:ℕ}(M:Mc s)(x:W)(h:x.head?=some true):tick (loop M) (some (st s x))= some (lC Fin.succ (tI (x.map some):Cfg s)):=by
 cases x with
 | nil=>cases h
 | cons b x=>
  cases b with
  | false=>cases h
  | true=>rfl
lemma smS{s:ℕ}(M:Mc s)(q a j u)(h:M q a=some (j,u)):loop M q.succ a=some (j.succ,u):=by simp[loop,h]
lemma rG{s:ℕ}(M:Mc s)(z:Cfg s)(y:W)(hh:tS M z=none)(hy:z.Tape=Tape.mk₁ (y.map some)):tick (loop M) (some (lC Fin.succ z))=some (st s y):=by
 have hm:M z.q z.Tape.head=none:=by
  simpa only[tS,mEN] using hh
 have h:loop M z.q.succ z.Tape.head=some (0,.write z.Tape.head):=by
  simp[loop,hm]
 change (loop M z.q.succ z.Tape.head).map _=_;rw[h];change some (⟨0,z.Tape.write z.Tape.head⟩:Cfg (s+1))=_;rw[wS,hy];rfl
lemma onR{s:ℕ}(M:Mc s)(x y:W)(t:ℕ)(go:x.head?=some true)(body:Clean M x y t):∃k,k<=t/\(tick (loop M))^[k+2] (some (st s x))=some (st s y):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=body;have run:=sim M (loop M) Fin.succ (smS M) (tI (x.map some)) z k he
 refine ⟨k,hk,?_⟩
 rw[itS',itS _ k,ent M x go,run,rG M z y hh hy]
lemma traj{s:ℕ}(M:Mc s)(x:ℕ->W)(k t:ℕ)(go:∀i<k,(x i).head?=some true)(stop:(x k).head?≠some true)(body:∀i<k,Clean M (x i) (x (i+1)) t):Clean (loop M) (x 0) (x k) (k*(t+2)):=by
 have tv:∀m,m<=k->∃n,n<=m*(t+2)/\(tick (loop M))^[n] (some (st s (x 0)))=some (st s (x m)):=fun m=>by
  induction m with
  | zero=>intro _;exact ⟨0,nZL _,rfl⟩
  | succ m ih=>
   intro hm;obtain ⟨n,hn,run⟩:=ih (by omega);obtain ⟨l,hl,r⟩:=onR M (x m) (x (m+1)) t (go m hm) (body m hm)
   exact ⟨l+2+n,by rw[Nat.succ_mul];omega,by rw[itA,run,r]⟩
 obtain ⟨n,hn,run⟩:=tv k le_rfl;exact ⟨n,st s (x k),hn,run,gF M (x k) stop,rfl⟩
lemma mnC{s:ℕ}{M:Mc s}{x y:W}{t t':ℕ}(h:Clean M x y t)(ht:t<=t'):Clean M x y t':=by obtain ⟨k,z,hk,he,hh,hy⟩:=h;exact ⟨k,z,le_trans hk ht,he,hh,hy⟩
lemma pT{ι:Type}{s:ℕ}(M:Mc s)(x:ι->ℕ->W)(k:ι->ℕ)(c d a p:ℕ)(go:∀i,∀j<k i,(x i j).head?=some true)(stop:∀i,(x i (k i)).head?≠some true)(ct:∀i,k i<=c*((x i 0).length+1)^d)(body:∀i,∀j<k i,Clean M (x i j) (x i (j+1)) (a*((x i 0).length+1)^p)):PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 refine ⟨s+1,loop M,c*(a+2),d+p,fun i=>?_⟩
 apply mnC (traj M (x i) (k i) _ (go i) (stop i) (body i));let n:=(x i 0).length+1;have hp:1<=n^p:=oP _ _ (sPs _);have ht:a*n^p+2<=(a+2)*n^p:=by rw[nAM];omega
 calc
  _<=c*n^d*((a+2)*n^p):=nMM (ct i) ht
  _=c*(a+2)*n^(d+p):=by rw[pow_add];ring
abbrev Edge{ι:Type}(k:ι->ℕ):={e:ι×ℕ // e.2<k e.1}
abbrev Reach{ι:Type}(k:ι->ℕ):={e:ι×ℕ // e.2<=k e.1}
lemma itP{ι:Type}(x:ι->ℕ->W)(k:ι->ℕ)(go:∀i,∀j<k i,(x i j).head?=some true)(stop:∀i,(x i (k i)).head?≠some true)(ct:∃c d:ℕ,∀i,k i<=c*((x i 0).length+1)^d)(wd:∃b q:ℕ,∀i,∀j<k i,(x i j).length+1<=b*((x i 0).length+1)^q)(body:PC (fun e:Edge k=>x e.1.1 e.1.2) (fun e:Edge k=>x e.1.1 (e.1.2+1))):PC (fun i=>x i 0) (fun i=>x i (k i)):=by
 obtain ⟨c,d,hct⟩:=ct;obtain ⟨b,q,hwd⟩:=wd;obtain ⟨s,M,a,p,hrun⟩:=body;apply pT M x k c d (a*b^p) (q*p) go stop hct;intro i j hj;apply mnC (hrun ⟨(i,j),hj⟩)
 calc
  _<=a*(b*((x i 0).length+1)^q)^p:= mLL _ (pL (hwd i j hj) p)
  _=a*b^p*((x i 0).length+1)^(q*p):=by rw[mul_pow,pow_mul,mul_assoc]
end Lp
namespace CT
open BT
def yes{s:ℕ}(r:ℕ)(q:Fin (s+1)):Fin (s+r+2+1):=⟨1+q.val,by omega⟩
def no(s:ℕ){r:ℕ}(q:Fin (r+1)):Fin (s+r+2+1):=⟨s+2+q.val,by omega⟩
def brM{s r:ℕ}(M:Mc s)(N:Mc r):Mc (s+r+2):=fun q a=>
 if ha:q.val=0 then
  if a=some true then some (yes r (0:Fin (s+1)),.write a)
  else some (no s (0:Fin (r+1)),.write a)
 else if hb:q.val<s+2 then (M ⟨q.val-1,by omega⟩ a).map (fun u=>(yes r u.1,u.2))
 else (N ⟨q.val-(s+2),by omega⟩ a).map (fun u=>(no s u.1,u.2))
lemma on_yes{s r:ℕ}(M:Mc s)(N:Mc r)(q:Fin (s+1))(a:OB):brM M N (yes r q) a=(M q a).map (fun u=>(yes r u.1,u.2)):=by
 have ha:(yes r q).val≠0:=by simp only[yes];omega
 have hb:(yes r q).val<s+2:=by simp only[yes];omega
 simp only[brM,dite_eq_right ha,dite_eq_left hb];have hq:(⟨(yes r q).val-1,by simp only[yes];omega⟩:Fin (s+1))=q:=by
  apply Fin.ext;simp[yes]
 rw[hq]
lemma on_no{s r:ℕ}(M:Mc s)(N:Mc r)(q:Fin (r+1))(a:OB):brM M N (no s q) a=(N q a).map (fun u=>(no s u.1,u.2)):=by
 have ha:(no s q).val≠0:=by simp only[no];omega
 have hb:¬(no s q).val<s+2:=by simp only[no];omega
 simp only[brM,dite_eq_right ha,dite_eq_right hb];have hq:(⟨(no s q).val-(s+2),by simp only[no];omega⟩:Fin (r+1))=q:=by
  apply Fin.ext;simp[no]
 rw[hq]
lemma dsp{s n:ℕ}(M:Mc s)(P:Mc n)(f:Fin (s+1)->Fin (n+1))(x y:W)(t:ℕ)(st:P 0 (Tape.mk₁ (x.map some)).head= some (f 0,.write (Tape.mk₁ (x.map some)).head))(next:∀q a,P (f q) a=(M q a).map (fun u=>(f u.1,u.2)))(run:Clean M x y t):Clean P x y (t+1):=by
 obtain ⟨k,z,hk,he,hh,hy⟩:=run;have h0:tick P (some (tI (x.map some)))= some (lC f (tI (x.map some):Cfg s)):=by
  change (P 0 (Tape.mk₁ (x.map some)).head).map _=_;rw[st];change some (⟨f 0,(Tape.mk₁ (x.map some)).write (Tape.mk₁ (x.map some)).head⟩:Cfg n)=_;rw[wS];rfl
 have h1:=sim M P f (by
  intro q c j u h;rw[next,h];rfl) (tI (x.map some)) z k he
 refine ⟨k+1,lC f z,by omega,?_,?_,hy⟩
 ·rw[itS,h0,h1]
 ·have hz:M z.q z.Tape.head=none:=by
   simpa only[tS,mEN] using hh
  change (P (f z.q) z.Tape.head).map _=none;rw[next,hz];rfl
lemma pdT(n a b p q:ℕ)(hab:a<=b)(hpq:p<=q):a*(n+1)^p+1<=(b+1)*(n+1)^q:=by have h1:=nMM hab (pR' (sPs n) hpq);have h2:=oP q (n+1) (sPs n);rw[nAM,one_mul];exact nAA h1 h2
lemma bH{ι:Type}(x y:ι->W)(ht:PC (fun i:{i // (x i).head?=some true}=>x i.val) (fun i=>y i.val))(hf:PC (fun i:{i // (x i).head?≠some true}=>x i.val) (fun i=>y i.val)):PC x y:=by
 obtain ⟨s,M,a,p,yR⟩:=ht;obtain ⟨r,N,b,q,nR⟩:=hf
 refine ⟨s+r+2,brM M N,a+b+1,p+q,fun i=>?_⟩
 by_cases h:(x i).head?=some true
 ·apply Lp.mnC _ (pdT (x i).length a (a+b) p (p+q) (nLAR _ _) (nLAR _ _))
  apply dsp M (brM M N) (yes r) _ _ _ _ (on_yes M N) (yR ⟨i,h⟩);have he:(Tape.mk₁ ((x i).map some)).head=some true:=by
   generalize x i=w at*
   cases w with
   | nil=>cases h
   | cons bit w=>exact h
  rw[he];rfl
 ·apply Lp.mnC _ (pdT (x i).length b (a+b) q (p+q) (nLAL _ _) (nLAL _ _))
  apply dsp N (brM M N) (no s) _ _ _ _ (on_no M N) (nR ⟨i,h⟩);have he:(Tape.mk₁ ((x i).map some)).head≠some true:=by
   generalize x i=w at*
   cases w with
   | nil=>exact h
   | cons bit w=>exact h
  simp only[brM,Fin.val_zero,dite_eq_left (rfl:(0:ℕ)=0),ite_eq_right he]
lemma rmF{ι:Type}(b:ι->Bool)(x:ι->W):PC (fun i=>b i::x i) x:= Rg.delAt 0 (fun _=>[]) (fun _=>rfl) b x
lemma rst{ι κ:Type}{x y:ι->W}(h:PC x y)(f:κ->ι):PC (fun i=>x (f i)) (fun i=>y (f i)):=by obtain ⟨s,M,c,p,run⟩:=h;exact ⟨s,M,c,p,fun i=>run (f i)⟩
open BT Rg
def rmb(b:Bool):Fin 4:=if b then 2 else 1
def rb:Mc 3:=fun q a=>
 match q.val with
 | 0=>some (rmb (a.getD false),.move .left)
 | 1=>if a.isSome then some (1,.move .left) else some (3,.write (some false))
 | 2=>if a.isSome then some (2,.move .left) else some (3,.write (some true))
 | _=>none
lemma rmL(b:Bool)(l r:W):run rb (L (rmb b) l r) (R 3 [] (b::(l.reverse++r))) (l.length+1):=by
 induction l generalizing r with
 | nil=>cases b <;> rfl
 | cons v l ih=>
  have h:run rb (L (rmb b) (v::l) r) (L (rmb b) l (v::r)) 1:=by
   cases b <;> rfl
  simpa only[rC,aA,sA,lK,Nat.one_add] using Rg.chain h (ih (v::r))
lemma rbR(l r:W):run rb (R 0 l.reverse r) (R 3 [] (r.headD false::(l++r))) (l.length+2):=by
 have h:run rb (R 0 l.reverse r) (L (rmb (r.headD false)) l.reverse r) 1:=by
  apply Rg.moveL
  cases r <;> rfl
 have g:=rmL (r.headD false) l.reverse r;rw[rR,lRv] at g;rw[show l.length+2=1+(l.length+1) by omega]
 exact Rg.chain h g
lemma peek{ι:Type}(k:ℕ)(l:ι->List ℕ)(rs:ι->W)(hln:∀i,(l i).length=k):PC (fun i=>(l i).flatMap F++rs i) (fun i=>(rs i).headD false::((l i).flatMap F++rs i)):=by
 refine ⟨k+3,seek k rb,2,1,fun i=>?_⟩
 apply sC k rb (l i) (hln i) (rs i) _ _ _ _ (rbR ((l i).flatMap F) (rs i)) rfl rfl;rw[lA,pow_one];omega
end CT
namespace Rg
open BT Lp
def ly(p:W)(a b c:ℕ)(r:W):W:=F a++(F b++(p++(F c++r)))
def drN(p r:W)(m j:ℕ):W:=ly p j j (m-j) r
def rfL(p r:W)(m j:ℕ):W:=ly p (m-j) m j r
lemma pF(n:ℕ)(hn:0<n)(r:W):(F n++r).head?=some true:=by cases n with | zero=>omega | succ n=>rw[F1];rfl
section R2
variable {ι:Type}(i:ℕ)(xs:ι->List ℕ)(hx:∀j,(xs j).length=i)
include hx
lemma dS(a c:ι->ℕ)(r:ι->W):PC (fun j=>ly ((xs j).flatMap F) (a j) (a j) (c j) (r j)) (fun j=>ly ((xs j).flatMap F) (a j+1) (a j+1) (c j-1) (r j)):=by
 have h₀:=decr (i+2) (fun j=>a j::a j::xs j) (fun j=>by simp[hx]) c r
 have h₁:=incr 1 (fun j=>[a j]) (fun _=>rfl) a (fun j=>(xs j).flatMap F++(F (c j-1)++r j))
 have h₂:=incr 0 (fun _=>[]) (fun _=>rfl) a (fun j=>F (a j+1)++((xs j).flatMap F++(F (c j-1)++r j)))
 simp only[fC,fN,aN,nA,aA] at h₀ h₁ h₂;exact seqC (seqC h₀ h₁) h₂
lemma rfS(a b c:ι->ℕ)(r:ι->W):PC (fun j=>ly ((xs j).flatMap F) (a j) (b j) (c j) (r j)) (fun j=>ly ((xs j).flatMap F) (a j-1) (b j) (c j+1) (r j)):=by
 have h₀:=incr (i+2) (fun j=>a j::b j::xs j) (fun j=>by simp[hx]) c r
 have h₁:=decr 0 (fun _=>[]) (fun _=>rfl) a (fun j=>F (b j)++((xs j).flatMap F++(F (c j+1)++r j)))
 simp only[fC,fN,nA,aA] at h₀ h₁;exact seqC h₀ h₁
lemma rSt(m:ι->ℕ)(r:ι->W):PC (fun j=>ly ((xs j).flatMap F) (m j) (m j) 0 (r j)) (fun j=>ly ((xs j).flatMap F) 0 (m j) (m j) (r j)):=by
 let p j:=(xs j).flatMap F;have h:PC (fun j=>rfL (p j) (r j) (m j) 0) (fun j=>rfL (p j) (r j) (m j) (m j)):=itP (fun j=>rfL (p j) (r j) (m j)) m (fun j t ht=>pF (m j-t) (by omega) _) (fun j=>by simp only[rfL,ly,nSS];exact fun h=>Bool.false_ne_true (Option.some.inj h)) ⟨1,1,fun j=>by simp only[rfL,ly,FL,lA,one_mul,pow_one];omega⟩ ⟨1,1,fun j t ht=>by simp only[rfL,ly,FL,lA,one_mul,pow_one];omega⟩
  (by simpa only[rfL,sSb] using rfS i (fun e:Edge m=>xs e.1.1) (fun e=>hx e.1.1) (fun e=>m e.1.1-e.1.2) (fun e=>m e.1.1) (fun e=>e.1.2) (fun e=>r e.1.1))
 simpa only[rfL,nSZ,nSS] using h
lemma dup(m:ι->ℕ)(r:ι->W):PC (fun j=>ly ((xs j).flatMap F) 0 0 (m j) (r j)) (fun j=>ly ((xs j).flatMap F) (m j) (m j) 0 (r j)):=by
 let p j:=(xs j).flatMap F;let y j t:=(F (m j-t)++r j).headD false::drN (p j) (r j) (m j) t;have pk:PC (fun e:Reach m=>drN (p e.1.1) (r e.1.1) (m e.1.1) e.1.2) (fun e=>y e.1.1 e.1.2):=by
  simpa only[y,p,drN,ly,fC,aA] using CT.peek (i+2) (fun e:Reach m=>e.1.2::e.1.2::xs e.1.1) (fun e=>F (m e.1.1-e.1.2)++r e.1.1) (fun e=>by simp[hx])
 have db:PC (fun e:Edge m=>drN (p e.1.1) (r e.1.1) (m e.1.1) e.1.2) (fun e=>drN (p e.1.1) (r e.1.1) (m e.1.1) (e.1.2+1)):=by
  simpa only[drN,sSb] using dS i (fun e:Edge m=>xs e.1.1) (fun e=>hx e.1.1) (fun e=>e.1.2) (fun e=>m e.1.1-e.1.2) (fun e=>r e.1.1)
 have hb:PC (fun e:Edge m=>y e.1.1 e.1.2) (fun e=>y e.1.1 (e.1.2+1)):= seqC (CT.rmF (fun e:Edge m=>(F (m e.1.1-e.1.2)++r e.1.1).headD false) (fun e=>drN (p e.1.1) (r e.1.1) (m e.1.1) e.1.2)) (seqC db (CT.rst pk (fun e:Edge m=>⟨(e.1.1,e.1.2+1),e.2⟩)))
 have hlp:PC (fun j=>y j 0) (fun j=>y j (m j)):=itP y m (fun j t ht=>by have hp:=pF (m j-t) (by omega) (r j);dsimp[y];revert hp;cases (F (m j-t)++r j) <;> simp) (fun j=>by simp[y,F0]) ⟨1,1,fun j=>by simp only[y,drN,ly,FL,lK,lA,one_mul,pow_one];omega⟩ ⟨2,1,fun j t ht=>by simp only[y,drN,ly,FL,lK,lA,pow_one];omega⟩ hb
 simpa only[drN,nSZ,nSS] using seqC (CT.rst pk (fun j=>⟨(j,0),nZL _⟩)) (seqC hlp (CT.rmF (fun j=>(F (m j-m j)++r j).headD false) (fun j=>drN (p j) (r j) (m j) (m j))))
lemma copy(m:ι->ℕ)(r:ι->W):PC (fun j=>(xs j).flatMap F++(F (m j)++r j)) (fun j=>F (m j)++((xs j).flatMap F++(F (m j)++r j))):=by let x j:=(xs j).flatMap F++(F (m j)++r j);exact seqC (seqC (insAt 0 (fun _=>[]) (fun _=>rfl) false x) (insAt 0 (fun _=>[]) (fun _=>rfl) false (fun j=>false::x j))) (seqC (dup i xs hx m r) (seqC (rSt i xs hx m r) (CT.rmF (fun _=>false) (fun j=>F (m j)++x j))))
end R2
def tM:Mc 3:=fun q a=>
 match q.val with
 | 0=>if a.isSome then some (0,.move .right) else some (1,.write (some false))
 | 1=>some (2,.move .left)
 | 2=>if a.isSome then some (2,.move .left) else some (3,.move .right)
 | _=>none
lemma rwM(l r:W):run tM (L 2 l r) (R 3 [] (l.reverse++r)) (l.length+1):=by
 induction l generalizing r with
 | nil=>exact moveR _ _ rfl
 | cons b l ih=>
  have h:run tM (L 2 (b::l) r) (L 2 l (b::r)) 1:=rfl;simpa only[rC,aA,sA,lK,Nat.one_add] using chain h (ih (b::r))
lemma sE(l r:W):run tM (R 0 l r) (R 1 (r.reverse++l) [false]) (r.length+1):=by
 induction r generalizing l with
 | nil=>rfl
 | cons b r ih=>
  have h:run tM (R 0 l (b::r)) (R 0 (b::l) r) 1:=rfl;simpa only[rC,aA,sA,lK,Nat.one_add] using chain h (ih (b::l))
lemma iF:PC (fun n=>List.replicate n true) F:=by
 refine ⟨3,tM,3,1,fun n=>?_⟩
 let w:=List.replicate n true;have a:=sE [] w;rw[aN] at a;have b:run tM (R 1 w.reverse [false]) (L 2 w.reverse [false]) 1:=moveL _ _ rfl;have c:=rwM w.reverse [false];rw[lRv,rR] at c;have h:=chain (chain a b) c
 refine ⟨_,_,?_,h,rfl,rfl⟩
 simp only[w,lP,pow_one];omega
end Rg
namespace Lang
open BT
variable {ι:Type}
def enc(v:Env)(w:W):W:=v.flatMap F++w
structure Frame(v r:ι->Env)(d:ℕ):Prop where
 size:∀i,(r i).length=d
 lookup:∀j,∃k:ℕ,∀i,read j (v i)=read k (r i)
 wd:∀i,((v i).flatMap F).length<=((r i).flatMap F).length
def Eval(f:Env->ℕ):Prop:= ∀{ι:Type} {v r:ι->Env} {d:ℕ},Frame v r d->∀w:ι->W,PC (fun i=>enc (r i) (w i)) (fun i=>F (f (v i))++enc (r i) (w i))
def Writes(g:Env->W):Prop:= ∀{ι:Type} {v r:ι->Env} {d:ℕ},Frame v r d->∀w:ι->W,PC (fun i=>enc (r i) (w i)) (fun i=>enc (r i) (g (v i)++w i))
lemma Frame.pre{v r:ι->Env}{d}(h:Frame v r d)(m:ι->ℕ):Frame v (fun i=>m i::r i) (d+1):=by
 refine ⟨fun i=>by simp[h.size],fun j=>?_,fun i=>?_⟩
 ·obtain ⟨k,hk⟩:=h.lookup j
  exact ⟨k+1,hk⟩
 ·simp only[fC,lA]
  exact (h.wd i).trans (nLAL _ _)
lemma Frame.extend{v r:ι->Env}{d}(h:Frame v r d)(m:ι->ℕ):Frame (fun i=>m i::v i) (fun i=>m i::r i) (d+1):=by
 refine ⟨(h.pre m).size,fun j=>?_,fun i=>?_⟩
 ·cases j with
  | zero=>exact ⟨0,fun i=>rfl⟩
  | succ j=>exact (h.pre m).lookup j
 ·simp only[fC,lA]
  exact Nat.add_le_add_left (h.wd i) _
lemma Frame.pull{v r:ι->Env}{d}(h:Frame v r d){J:Type}(p:J->ι):Frame (v∘p) (r∘p) d:=by
 refine ⟨fun j=>h.size (p j),fun i=>?_,fun j=>h.wd (p j)⟩
 obtain ⟨k,hk⟩:=h.lookup i;exact ⟨k,fun j=>hk (p j)⟩
open BT Lp
lemma pC(n:ℕ)(w:ι->W):PC w (fun i=>F n++w i):=by
 induction n with
 | zero=>exact Rg.insAt 0 (fun _=>[]) (fun _=>rfl) false w
 | succ n ih=>
  exact seqC ih (Rg.incr 0 (fun _=>[]) (fun _=>rfl) (fun _=>n) w)
lemma down1(n:ι->ℕ)(w:ι->W):PC (fun i=>F (n i)++w i) (fun i=>F (n i-1)++w i):= Rg.decr 0 (fun _=>[]) (fun _=>rfl) n w
lemma cD(k:ι->ℕ)(r:ι->ℕ->W)(wd:∃b q:ℕ,∀i,∀j<k i,(r i j).length<=b*(k i+(r i 0).length+1)^q)(step:PC (fun e:Edge k=>F (k e.1.1-e.1.2)++r e.1.1 e.1.2) (fun e=>F (k e.1.1-e.1.2)++r e.1.1 (e.1.2+1))):PC (fun i=>F (k i)++r i 0) (fun i=>r i (k i)):=by
 let x:=fun i j=>F (k i-j)++r i j
 have run:PC (fun i=>x i 0) (fun i=>x i (k i)):=by
  apply itP x k
  ·intro i j hj
   have e:k i-j=(k i-(j+1))+1:=by omega
   simp[x,e,field,rpS]
  ·intro i
   simp[x,field]
  ·refine ⟨1,1,fun i=>?_⟩
   simp only[x,lA,FL,pow_one,one_mul];omega
  ·obtain ⟨b,q,h⟩:=wd
   refine ⟨b+1,max q 1,fun i j hj=>?_⟩
   simp only[x,lA,FL,nSZ];have pos:1<=k i+1+(r i 0).length+1:=by omega
   have h1:=mLL b (pL (show k i+(r i 0).length+1<=k i+1+(r i 0).length+1 by omega) q)
   have h2:=mLL b (pR' pos (le_max_left q 1));have h3:=pR' pos (le_max_right q 1);rw[pow_one] at h3;rw[nAM,one_mul];have h4:=h i j hj;omega
  ·simpa only[x,sSb] using (seqC step (down1 (fun e:Edge k=>k e.1.1-e.1.2) (fun e=>r e.1.1 (e.1.2+1))))
 simp only[x,nSS,nSZ] at run;exact seqC run (Rg.delAt 0 (fun _=>[]) (fun _=>rfl) (fun _=>false) (fun i=>r i (k i)))
lemma igS(x:ι->W):PC x x:=by exact ⟨0,fun _ _=>none,0,0,fun i=>⟨0,tI ((x i).map some),nZL _,rfl,rfl,rfl⟩⟩
lemma wipe(k:ι->ℕ)(x:ι->W):PC (fun i=>F (k i)++x i) x:=by
 apply cD k (fun i _=>x i)
 ·exact ⟨1,1,fun i j _=>by rw[pow_one,one_mul];omega⟩
 ·exact igS _
lemma lR(j:ℕ):Eval (read j):=by
 intro ι v r d h w;obtain ⟨k,hk⟩:=h.lookup j;simp only[hk]
 by_cases p:k<d
 ·have lt (i:ι):k<(r i).length:=by rw[h.size];exact p
  have len (i:ι):((r i).take k).length=k:=by
   rw[List.length_take,min_eq_left (lt i).le]
  have e (i:ι):enc (r i) (w i)= ((r i).take k).flatMap F++(F (read k (r i))++enc ((r i).drop (k+1)) (w i)):=by
   have e':=List.take_append_drop k (r i);rw[List.drop_eq_getElem_cons (lt i)] at e';have E:=congrArg (fun t=>enc t (w i)) e'.symm
   simpa only[enc,fA,fC,aA,read,List.getElem?_eq_getElem (lt i),Option.getD_some] using E
  simp only[e];exact Rg.copy k (fun i=>(r i).take k) len (fun i=>read k (r i)) (fun i=>enc ((r i).drop (k+1)) (w i))
 ·have e (i:ι):read k (r i)=0:=by
   have l:(r i).length<=k:=by rw[h.size];omega
   simp[read,List.getElem?_eq_none l]
  simp only[e];exact pC 0 _
lemma sP(a b:ι->ℕ)(w:ι->W):PC (fun i=>F (b i)++(F (a i)++w i)) (fun i=>F (a i+b i)++w i):=by
 apply cD b (fun i j=>F (a i+j)++w i)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[lA,FL,pow_one,one_mul];omega
 ·simpa only[fC,fN,aN,nAs] using Rg.incr 1 (fun e:Edge b=>[b e.1.1-e.1.2]) (fun _=>rfl) (fun e=>a e.1.1+e.1.2) (fun e=>w e.1.1)
lemma dP(a b:ι->ℕ)(w:ι->W):PC (fun i=>F (b i)++(F (a i)++w i)) (fun i=>F (a i-b i)++w i):=by
 apply cD b (fun i j=>F (a i-j)++w i)
 ·refine ⟨1,1,fun i j _=>?_⟩
  simp only[lA,FL,pow_one,one_mul];omega
 ·simpa only[fC,fN,aN,sSb] using Rg.decr 1 (fun e:Edge b=>[b e.1.1-e.1.2]) (fun _=>rfl) (fun e=>a e.1.1-e.1.2) (fun e=>w e.1.1)
lemma Eval.bin{f g}(h:Eval f)(q:Eval g)(op:ℕ->ℕ->ℕ)(two:∀{J:Type} (a b:J->ℕ) (w:J->W), PC (fun i=>F (b i)++(F (a i)++w i)) (fun i=>F (op (a i) (b i))++w i)):Eval (fun v=>op (f v) (g v)):=by
 intro ι v r d t w;let a:=fun i=>f (v i)
 let b:=fun i=>g (v i)
 have hq:=q (t.pre a) w;simp only[enc,fC,aA] at hq;exact seqC (seqC (h t w) hq) (two a b (fun i=>enc (r i) (w i)))
lemma fH(n:ℕ)(x:W):(F n++x).head?=some true↔0<n:=by
 cases n with
 | zero=>simp[field]
 | succ n=>simp[field,rpS]
theorem halfVal(m:ι->ℕ)(w:ι->W):PC (fun i=>field (m i)++w i) (fun i=>field (m i/2)++w i):=by
 let k:=fun i=>m i/2;let x:=fun i j=>F (m i-1-2*j)++(F j++w i)
 have s0:PC (fun i=>F (m i)++w i) (fun i=>x i 0):=seqC (down1 m w) (by simpa only[x,Nat.mul_zero,nSZ,F0,sA,fC,fN,aN] using Rg.insAt 1 (fun i=>[m i-1]) (fun _=>rfl) false w)
 have st:PC (fun e:Edge k=>x e.1.1 e.1.2) (fun e=>x e.1.1 (e.1.2+1)):=by
  have d1:=down1 (fun e:Edge k=>m e.1.1-1-2*e.1.2) (fun e=>F e.1.2++w e.1.1)
  have d2:=down1 (fun e:Edge k=>m e.1.1-1-2*e.1.2-1) (fun e=>F e.1.2++w e.1.1)
  have i1:=Rg.incr 1 (fun e:Edge k=>[m e.1.1-1-2*(e.1.2+1)]) (fun _=>rfl) (fun e=>e.1.2) (fun e=>w e.1.1)
  simp only[fC,fN,aN] at i1;simpa only[x,show ∀e:Edge k,m e.1.1-1-2*e.1.2-1-1=m e.1.1-1-2*(e.1.2+1) from fun _=>by omega] using seqC (seqC d1 d2) i1
 have lp:PC (fun i=>x i 0) (fun i=>x i (k i)):=Lp.itP x k (fun i j hj=>(fH _ _).mpr (by dsimp[k] at hj;omega)) (fun i h=>by have:=(fH _ _).mp h;dsimp[k] at this;omega) ⟨1,1,fun i=>by simp only[x,lA,FL,pow_one,one_mul,k];omega⟩ ⟨1,1,fun i j hj=>by dsimp only[k] at hj;simp only[x,lA,FL,pow_one,one_mul];omega⟩ st
 have fin:PC (fun i=>x i (k i)) (fun i=>F (m i/2)++w i):=by
  simpa only[x,k,show ∀i,m i-1-2*(m i/2)=0 from fun i=>by omega,F0,sA] using CT.rmF (fun _:ι=>false) (fun i=>F (m i/2)++w i)
 exact seqC s0 (seqC lp fin)
lemma Eval.div2{f}(h:Eval f):Eval (fun v=>f v/2):=fun {_ v r _} t w=>seqC (h t w) (halfVal (fun i=>f (v i)) (fun i=>enc (r i) (w i)))
lemma Eval.brM{a b f g}(ha:Eval a)(hb:Eval b)(hf:Eval f)(hg:Eval g):Eval (fun v=>if a v<b v then f v else g v):=by
 intro ι v r d t w;let m:=fun i=>b (v i)-a (v i)
 let x:=fun i=>enc (r i) (w i)
 let z:=fun i=>F (m i)++x i
 have first:PC x z:=(Eval.bin hb ha Nat.sub dP) t w
 refine seqC first (CT.bH z _ ?_ ?_)
 ·let J:={i // (z i).head?=some true}
  have he (i:J):a (v i.val)<b (v i.val):=Nat.sub_pos_iff_lt.mp ((fH (m i.val) (x i.val)).mp i.property);simp only[he,ite_true];exact seqC (wipe (fun i:J=>m i.val) (fun i=>x i.val)) (hf (t.pull (fun i:J=>i.val)) (fun i=>w i.val))
 ·let J:={i // (z i).head?≠some true}
  have he (i:J):¬a (v i.val)<b (v i.val):=fun hl=>i.property ((fH (m i.val) (x i.val)).mpr (Nat.sub_pos_of_lt hl))
  simp only[he,ite_false];exact seqC (wipe (fun i:J=>m i.val) (fun i=>x i.val)) (hg (t.pull (fun i:J=>i.val)) (fun i=>w i.val))
private lemma acc(a t z:ι->ℕ)(w:ι->W):PC (fun i=>F (t i)++(F (a i)++(F (z i)++w i))) (fun i=>F (t i)++(F (a i)++(F (z i+a i)++w i))):=by
 let r:=fun i j=>F (t i)++(F (a i)++(F (z i+j)++w i))
 have dup:PC (fun i=>r i 0) (fun i=>F (a i)++r i 0):=by
  simpa only[r,nAZ,fC,fN,aN] using Rg.copy 1 (fun i=>[t i]) (fun _=>rfl) a (fun i=>F (z i)++w i)
 refine seqC dup (cD a r ?_ ?_)
 ·refine ⟨1,1,fun i j hj=>?_⟩
  simp only[r,lA,FL,pow_one,one_mul];omega
 ·simpa only[r,fC,fN,aN,aA,nAs] using Rg.incr 3 (fun e:Edge a=>
    [a e.1.1-e.1.2,t e.1.1,a e.1.1]) (fun _=>rfl)
    (fun e=>z e.1.1+e.1.2) (fun e=>w e.1.1)
lemma prd(a b:ι->ℕ)(w:ι->W):PC (fun i=>F (b i)++(F (a i)++w i)) (fun i=>F (a i*b i)++w i):=by
 let r:=fun i j=>F (a i)++(F (a i*j)++w i)
 have s0:PC (fun i=>F (b i)++(F (a i)++w i)) (fun i=>F (b i)++r i 0):=by
  simpa only[r,Nat.mul_zero,F0,cAp,nA,fC,fN,aN,aA] using Rg.insAt 2 (fun i=>[b i,a i]) (fun _=>rfl) false w
 refine seqC s0 (seqC (cD b r ?_ ?_) (wipe a (fun i=>F (a i*b i)++w i)))
 ·refine ⟨2,2,fun i j hj=>?_⟩
  simp only[r,lA,FL,Nat.mul_zero];let N:=b i+(a i+1+(0+1+(w i).length))+1;have bound:a i*j<=N^2:=by
   rw[pow_two];exact nMM (by unfold N;omega) (by unfold N;omega)
  have lnr:N<=N^2:=Nat.le_self_pow (by decide) _
  unfold N at bound lnr;omega
 ·simpa only[r,Nat.mul_succ] using acc (fun e:Edge b=>a e.1.1) (fun e=>b e.1.1-e.1.2) (fun e=>a e.1.1*e.1.2) (fun e=>w e.1.1)
private def Mj(f:Env->ℕ):Prop:= ∃c k:ℕ,∀v:Env,f v<=c*((v.flatMap F).length+1)^k
private lemma mC(a:ℕ):Mj (fun _=>a):= ⟨a,0,by simp⟩
private lemma mS:Mj (fun v=>(v.flatMap F).length+1):= ⟨1,1,by simp⟩
private lemma mM{f g:Env->ℕ}(hf:Mj f)(h:∀v,g v<=f v):Mj g:=by obtain ⟨c,k,hk⟩:=hf;exact ⟨c,k,fun v=>(h v).trans (hk v)⟩
private lemma mA{f g:Env->ℕ}(hf:Mj f)(hg:Mj g):Mj (fun v=>f v+g v):=by
 obtain ⟨c,k,hk⟩:=hf;obtain ⟨d,l,hl⟩:=hg
 refine ⟨c+d,max k l,fun v=>?_⟩
 rw[nAM];have pos:0<(v.flatMap F).length+1:=sPs _;exact nAA ((hk v).trans (mLL c (pR' pos (le_max_left k l)))) ((hl v).trans (mLL d (pR' pos (le_max_right k l))))
private lemma mP{f g:Env->ℕ}(hf:Mj f)(hg:Mj g):Mj (fun v=>f v*g v):=by
 obtain ⟨c,k,hk⟩:=hf;obtain ⟨d,l,hl⟩:=hg
 refine ⟨c*d,k+l,fun v=>?_⟩
 rw[pow_add,mul_mul_mul_comm];exact nMM (hk v) (hl v)
private lemma rLe(v:Env)(i:ℕ):read i v<=(v.flatMap F).length:=by
 induction v generalizing i with
 | nil=>simp[read]
 | cons a v ih=>
  rw[fC,lA]
  cases i with
  | zero=>
   change a<=_;simp[field];omega
  | succ i=>exact (ih i).trans (nLAL _ _)
theorem Num.bound{f}(hf:Num f):∃c k:ℕ,∀v:Env,f v<=c*((v.flatMap F).length+1)^k:=by
 change Mj f
 induction hf with
 | const a=>exact mC a
 | var i=>exact mM mS (fun v=>(rLe v i).trans (Nat.le_succ _))
 | add _ _ a b=>exact mA a b
 | sub _ _ a _=>exact mM a (fun _=>Nat.sub_le _ _)
 | mul _ _ a b=>exact mP a b
 | div2 _ a=>exact mM a (fun _=>Nat.div_le_self _ 2)
 | cond _ _ _ _ _ _ a b=>
  apply mM (mA a b);intro v
  split <;> omega
private lemma cLe{g:Env->W}{c k:ℕ}(h:∀v:Env,(g v).length<=c*((v.flatMap F).length+1)^k)(v:Env)(j:ℕ):((List.range j).reverse.flatMap (fun i=>g (i::v))).length<=c*(j+(v.flatMap F).length+1)^(k+1):=by
 let D:=j+(v.flatMap F).length+1;have ea (i:ℕ) (hi:i<j):(g (i::v)).length<=c*D^k:=by
  apply (h _).trans;apply mLL;apply pL;dsimp only[D];simp only[fC,lA,FL];omega
 have tt (m:ℕ) (hm:m<=j):((List.range m).reverse.flatMap (fun i=>g (i::v))).length<=c*D^k*m:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[rgS,rA,rSg,sA,fC,lA,Nat.mul_succ,Nat.add_comm (c*D^k*m)];exact nAA (ea m hm) (ih (by omega))
 change _<=c*D^(k+1);rw[pow_succ,←Nat.mul_assoc];exact (tt j le_rfl).trans (mLL _ (show j<=D by unfold D;omega))
theorem Print.bound{g}(hg:Print g):∃c k:ℕ,∀v:Env,(g v).length<=c*((v.flatMap F).length+1)^k:=by
 change Mj (fun v=>(g v).length)
 induction hg with
 | fieldOf h=>
  apply mM (mA h.bound (mC 1));intro v;simp[field]
 | nil=>exact mC 0
 | append _ _ a b=>
  simp only[lA];exact mA a b
 | @loop f g hf _ ih=>
  obtain ⟨c,k,hk⟩:=ih;obtain ⟨d,l,hl⟩:=mA hf.bound mS
  refine ⟨c*d^(k+1),l*(k+1),fun v=>?_⟩
  apply (cLe hk v (f v)).trans;rw[nAs,pow_mul,Nat.mul_assoc];have h:=pL (hl v) (k+1);rw[mul_pow] at h;exact mLL _ h
private lemma eC(m:ℕ)(r:Env)(w:W):enc (m::r) w=F m++enc r w:=by simp only[enc,fC,aA]
lemma wF{f:Env->ℕ}(ev:Eval f):Writes (fun v=>F (f v)):=by
 intro ι v r d h w;let k:=fun i=>f (v i)
 let x:=fun i (j:ℕ)=>enc (r i) (F j++w i)
 have zero:PC (fun i=>F (k i)++enc (r i) (w i)) (fun i=>F (k i)++x i 0):=by
  have e:=Rg.insAt (d+1) (fun i=>k i::r i) (fun i=>by simp[h.size]) false w
  simpa only[x,enc,fC,aA,F0,sA] using e
 have wd:∃b q:ℕ,∀i,∀j<k i,(x i j).length<=b*(k i+(x i 0).length+1)^q:=by
  refine ⟨1,1,fun i j hj=>?_⟩
  simp only[x,enc,lA,FL,pow_one,one_mul];omega
 have step:PC (fun e:Edge k=>F (k e.1.1-e.1.2)++x e.1.1 e.1.2) (fun e=>F (k e.1.1-e.1.2)++x e.1.1 (e.1.2+1)):=by
  have inc:=Rg.incr (d+1) (fun e:Edge k=>(k e.1.1-e.1.2)::r e.1.1) (fun e=>by simp[h.size]) (fun e=>e.1.2) (fun e=>w e.1.1)
  simpa only[x,enc,fC,aA] using inc
 exact seqC (ev h w) (seqC zero (cD k x wd step))
def dT(g:Env->W)(v:Env)(j:ℕ):W:= (List.range j).reverse.flatMap (fun i=>g (i::v))
lemma dSu(g:Env->W)(v:Env)(j:ℕ):dT g v (j+1)=g (j::v)++dT g v j:=by simp only[dT,rgS,rA,rSg,sA,fC]
private def dW{ι:Type}(g:Env->W)(v r:ι->Env)(w:ι->W)(i:ι)(j:ℕ):W:= F j++enc (r i) (dT g (v i) j++w i)
private lemma pB{ι:Type}{g:Env->W}(hg:Print g){v r:ι->Env}{d:ℕ}(h:Frame v r d)(k:ι->ℕ)(w:ι->W):∃b p:ℕ,∀i,∀j<k i,(dW g v r w i j).length<=b*(k i+(dW g v r w i 0).length+1)^p:=by
 obtain ⟨c,l0,h0⟩:=hg.bound;let l:=l0+1;have hc:=cLe h0
 refine ⟨c+1,max l 1,fun i j hj=>?_⟩
 let D:=k i+(dW g v r w i 0).length+1;have hd:D=k i+(1+((r i).flatMap F).length+(w i).length)+1:=by
  simp only[D,dW,enc,lA,FL];have he:(dT g (v i) 0).length=0:=rfl;rw[he];omega
 have h₁:j+((v i).flatMap F).length+1<=D:=by
  have:=h.wd i
  omega
 have pos:0<D:=by omega
 have h₂:(dT g (v i) j).length<=c*D^(max l 1):=by
  apply (hc (v i) j).trans;exact mLL c ((pL h₁ l).trans (pR' pos (le_max_left l 1)))
 have h₃:=pR' pos (le_max_right l 1);rw[pow_one] at h₃;change _<=(c+1)*D^(max l 1);rw[nAM,one_mul];simp only[dW,enc,lA,FL];omega
private lemma pS{ι:Type}{g:Env->W}(body:Writes g){v r:ι->Env}{d:ℕ}(h:Frame v r d)(k:ι->ℕ)(w:ι->W):PC (fun e:Edge k=>F (k e.1.1-e.1.2)++dW g v r w e.1.1 e.1.2) (fun e=>F (k e.1.1-e.1.2)++dW g v r w e.1.1 (e.1.2+1)):=by
 let a:=fun e:Edge k=>e.1.1
 let j:=fun e:Edge k=>e.1.2
 let m:=fun e=>k (a e)-j e
 let rs:=fun e=>dT g (v (a e)) (j e)++w (a e)
 have run:=body (((h.pull a).extend j).pre m) rs;simp only[eC,Function.comp_apply] at run;have inc:=Rg.incr 1 (fun e=>[m e]) (fun _=>rfl) j (fun e=>enc (r (a e)) (g (j e::v (a e))++rs e))
 simp only[fC,fN,aN] at inc;have bt:=seqC run inc;simpa only[dW,dSu,aA,a,j,m,rs] using bt
lemma wL{f:Env->ℕ}{g:Env->W}(ev:Eval f)(hg:Print g)(body:Writes g):Writes (fun v=>(List.range (f v)).reverse.flatMap (fun i=>g (i::v))):=by
 intro ι v r d h w;let k:=fun i=>f (v i)
 have init:=pC 0 (fun i=>enc (r i) (w i))
 have ct:=ev (h.pre (fun _=>0)) w
 simp only[eC] at ct;have st:PC (fun i=>enc (r i) (w i)) (fun i=>F (k i)++dW g v r w i 0):=by
  simpa only[dW,k,show ∀x,dT g x 0=[] from fun _=>rfl,nA] using seqC init ct
 have loop:=cD k (dW g v r w) (pB hg h k w) (pS body h k w);have fn:=wipe k (fun i=>enc (r i) (dT g (v i) (k i)++w i))
 exact seqC (seqC st loop) fn
theorem Print.writes{g}(hg:Print g)(nu:∀f,Num f->Eval f):Writes g:=by
 induction hg with
 | fieldOf hf=>exact wF (nu _ hf)
 | nil=>
  intro ι v r d h w;exact igS _
 | @append f g _ _ left right=>
  intro ι v r d h w;simpa only[aA] using seqC (right h w) (left h (fun i=>g (v i)++w i))
 | loop hf hb body=>exact wL (nu _ hf) hb body
lemma evaluate(f:Env->ℕ)(hf:Num f):Eval f:=by
 induction hf with
 | const n=>intro ι v r d h w;exact pC n _
 | var j=>exact lR j
 | add _ _ a b=>exact a.bin b Nat.add sP
 | sub _ _ a b=>exact a.bin b Nat.sub dP
 | mul _ _ a b=>exact a.bin b Nat.mul prd
 | div2 _ a=>exact a.div2
 | cond _ _ _ _ a b c d=>exact a.brM b c d
theorem render{g:Env->W}(h:Print g):PolyTransduces (fun n=>List.replicate n true) (fun n=>g [n]):=by
 have init:PC (fun n=>List.replicate n true) F:= Rg.iF
 have sg:Frame (fun n:ℕ=>[n]) (fun n=>[n]) 1:= ⟨fun _=>rfl,fun j=>⟨j,fun _=>rfl⟩,fun _=>le_rfl⟩
 have go:PC F (fun n=>F n++g [n]):=by
  simpa only[enc,fC,fN,aN] using h.writes evaluate sg (fun _=>[])
 obtain ⟨s,M,c,k,hM⟩:=seqC (seqC init go) (wipe id (fun n=>g [n]))
 exact ⟨s,M,c,k,fun n=>fgt (hM n)⟩
end Lang
namespace Infra
open Lang
open Function renaming update -> upd, update_self -> uS, update_of_ne -> uN
open Finset renaming sum_congr -> sCg, sum_eq_zero -> sEZ, sum_eq_single -> sES, sum_le_sum -> sLS
open Complex renaming normSq -> nSq, normSq_nonneg -> nNN
open Print renaming fieldOf -> fO, append -> pA
abbrev NCode:=List (ℕ×ℕ)
inductive RawQGate where
 | rnand (a b d:ℕ) | H (q:ℕ) | T (q:ℕ) | CNOT (c t:ℕ) deriving DecidableEq
private abbrev RG:=RawQGate
def RawQGate.code:RG->Word
 | .rnand a b d=>F 0++F a++F b++F d | .H q=>F 1++F q | .T q=>F 2++F q | .CNOT c t=>F 3++F c++F t
def RawQGate.Valid(w:ℕ):RG->Prop
 | .rnand a b d=>a<w/\b<w/\d<w/\a≠d/\b≠d | .H q=>q<w | .T q=>q<w | .CNOT c t=>c<w/\t<w
def RawQGate.WritesTo(Act:ℕ->Prop):RG->Prop
 | .rnand _ _ d=>Act d | .H q=>Act q | .T q=>Act q | .CNOT _ t=>Act t
abbrev QValid(w:ℕ)(gs:List RG):Prop:=∀g∈gs,g.Valid w
private abbrev QV:=QValid
section Gates
variable {w:ℕ}
def RawQGate.toQGate:(g:RG)->g.Valid w->QGate w
 | .rnand a b d,h=>.rnand ⟨⟨a,h.1⟩,⟨b,h.2.1⟩,⟨d,h.2.2.1⟩,fun e=>h.2.2.2.1 (congrArg Fin.val e),fun e=>h.2.2.2.2 (congrArg Fin.val e)⟩
 | .H q,h=>.H ⟨q,h⟩ | .T q,h=>.T ⟨q,h⟩ | .CNOT c t,h=>.CNOT ⟨c,h.1⟩ ⟨t,h.2⟩
lemma RawQGate.toQGate_code(g:RG)(h:g.Valid w):(g.toQGate h).code=g.code:=by cases g <;> rfl
def toQGateList:(gs:List RG)->QV w gs->List (QGate w)
 | [],_=>[] | g::gs,h=>g.toQGate (h g mCS)::toQGateList gs (fun x hx=>h x (mCM _ hx))
private abbrev TQ:=@toQGateList
@[simp] lemma toQGateList_length(gs:List RG)(h:QV w gs):(TQ gs h).length=gs.length:=by induction gs with | nil=>rfl | cons g gs ih=>dsimp only[TQ,toQGateList];rw[lK,lK,ih]
lemma toQGateList_code(gs:List RG)(h:QV w gs):(TQ gs h).flatMap QGate.code=gs.flatMap RawQGate.code:=by induction gs with | nil=>rfl | cons g gs ih=>dsimp only[TQ,toQGateList];rw[fC,fC,RawQGate.toQGate_code,ih]
lemma toQGateList_eq{g₁ g₂:List RG}(e:g₁=g₂)(h₁:QV w g₁)(h₂:QV w g₂):TQ g₁ h₁=TQ g₂ h₂:=by subst e;rfl
lemma toQGateList_append(u v:List RG)(h:QV w (u++v)):TQ (u++v) h=TQ u (fun g hg=>h g (mAL _ hg))++TQ v (fun g hg=>h g (mAR _ hg)):=by induction u with | nil=>rfl | cons g u ih=>dsimp only[cAp,TQ,toQGateList];exact congrArg _ (ih _)
lemma toQGateList_reverse(gs:List RG)(h:QV w gs):TQ gs.reverse (fun g hg=>h g (mRv'.mp hg))=(TQ gs h).reverse:=by
 induction gs with
 | nil=>rfl
 | cons g gs ih=>
  have ht:QV w gs:=fun x hx=>h x (mCM _ hx)
  rw[toQGateList_eq rC _ (fun x hx=>h x (mRv'.mp (rC▸hx))),toQGateList_append,toQGateList_eq rfl _ (fun x hx=>ht x (mRv'.mp hx)),ih ht];dsimp only[TQ,toQGateList];exact rC.symm
end Gates
def Holds(p:ℕ->ℕ×ℕ->Prop)(b:ℕ):NCode->Prop
 | []=>True | g::gs=>p b g/\Holds p (b+1) gs
lemma holdsCat{p:ℕ->ℕ×ℕ->Prop}{b:ℕ}{u v:NCode}:Holds p b (u++v)↔Holds p b u/\Holds p (b+u.length) v:=by
 induction u generalizing b with | nil=>simp[Holds] | cons a u ih=>simp only[cAp,Holds,ih,lK,and_assoc];rw[show b+1+u.length=b+(u.length+1) by omega]
lemma flatMap_range_length{α:Type}(m s:ℕ)(f:ℕ->List α)(hl:∀i<m,(f i).length=s):((List.range m).flatMap f).length=m*s:=by
 induction m with | zero=>simp | succ m ih=>rw[rgS,fA,fC,fN,aN,lA,ih (fun i hi=>hl i (by omega)),hl m (Nat.lt_succ_self m),Nat.succ_mul]
lemma holds_flatMap_range_iff(p:ℕ->ℕ×ℕ->Prop)(b m s:ℕ)(f:ℕ->NCode)(hl:∀i<m,(f i).length=s):Holds p b ((List.range m).flatMap f)↔∀i<m,Holds p (b+i*s) (f i):=by
 induction m with
 | zero=>simp[Holds]
 | succ m ih=>
  rw[rgS,fA,fC,fN,aN,holdsCat,flatMap_range_length m s f (fun i hi=>hl i (by omega)),ih (fun i hi=>hl i (by omega))]
  exact ⟨fun ⟨h1,h2⟩ i hi=>by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl;exact h1 i h;exact h2,fun h=>⟨fun i hi=>h i (by omega),h m (Nat.lt_succ_self m)⟩⟩
def Prior(b:ℕ)(g:ℕ×ℕ):Prop:=g.1<b/\g.2<b
def SatB(v:ℕ->Fin 2)(b:ℕ)(g:ℕ×ℕ):Prop:=v b=1-v g.1*v g.2
theorem satB_unique{b:ℕ}{gs:NCode}(hp:Holds Prior b gs){v₁ v₂:ℕ->Fin 2}(h1:Holds (SatB v₁) b gs)(h2:Holds (SatB v₂) b gs)(h0:∀j<b,v₁ j=v₂ j):∀j<b+gs.length,v₁ j=v₂ j:=by
 induction gs generalizing b with
 | nil=>simpa using h0
 | cons g gs ih=>
  have hb:v₁ b=v₂ b:=by rw[h1.1,h2.1,h0 g.1 hp.1.1,h0 g.2 hp.1.2]
  intro j hj;exact ih hp.2 h1.2 h2.2 (fun k hk=>by rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h|rfl;exact h0 k h;exact hb) j (by simp at hj;omega)
def toRaw(b:ℕ):NCode->List RG
 | []=>[] | g::gs=>.rnand g.1 g.2 b::toRaw (b+1) gs
@[simp] lemma toRaw_length(b:ℕ)(gs:NCode):(toRaw b gs).length=gs.length:=by induction gs generalizing b with | nil=>rfl | cons _ _ ih=>simp[toRaw,ih]
lemma toRaw_append(b:ℕ)(u v:NCode):toRaw b (u++v)=toRaw b u++toRaw (b+u.length) v:=by
 induction u generalizing b with | nil=>simp[toRaw] | cons g u ih=>simp only[cAp,toRaw,ih,lK];rw[show b+1+u.length=b+(u.length+1) by omega]
lemma toRaw_flatMap_range(b m s:ℕ)(f:ℕ->NCode)(hl:∀i<m,(f i).length=s):toRaw b ((List.range m).flatMap f)=(List.range m).flatMap (fun i=>toRaw (b+i*s) (f i)):=by
 induction m with | zero=>simp[toRaw] | succ m ih=>rw[rgS,fA,fC,fN,aN,fA,fC,fN,aN,toRaw_append,flatMap_range_length m s f (fun i hi=>hl i (by omega)),ih (fun i hi=>hl i (by omega))]
lemma toRaw_writesTo{b:ℕ}(gs:NCode)(Act:ℕ->Prop)(h:∀k,b<=k->k<b+gs.length->Act k):∀g∈toRaw b gs,g.WritesTo Act:=by
 induction gs generalizing b with | nil=>intro _ h;cases h | cons _ gs ih=>intro g hg;rcases mCn.mp hg with rfl|hg;exact h b le_rfl (by simp);exact ih (fun k h1 h2=>h k (by omega) (by simp;omega)) g hg
section Nands
variable {w:ℕ}
abbrev NoDupDst(C:List (Nand w)):Prop:=C.Pairwise (fun g h=>g.dst≠h.dst)
private def mkN(a b d:ℕ)(ha:a<w)(hb:b<w)(hd:d<w)(h1:a<d)(h2:b<d):Nand w:=
 ⟨⟨a,ha⟩,⟨b,hb⟩,⟨d,hd⟩,fun e=>by have:=congrArg Fin.val e;dsimp at this;omega,fun e=>by have:=congrArg Fin.val e;dsimp at this;omega⟩
def toNands(b:ℕ):(gs:NCode)->Holds Prior b gs->b+gs.length<=w->List (Nand w)
 | [],_,_=>[] | g::gs,⟨⟨ha,hb⟩,hr⟩,hf=>mkN g.1 g.2 b (by simp at hf;omega) (by simp at hf;omega) (by simp at hf;omega) ha hb::toNands (b+1) gs hr (by simp at hf;omega)
def liftBits(x:Bits w):ℕ->Fin 2:=fun i=>if h:i<w then x ⟨i,h⟩ else 0
lemma liftBits_lt(x:Bits w){i:ℕ}(hi:i<w):liftBits x i=x ⟨i,hi⟩:=dite_eq_left hi
lemma qValid_toRaw{b:ℕ}(gs:NCode)(hp:Holds Prior b gs)(hf:b+gs.length<=w):QValid w (toRaw b gs):=by
 induction gs generalizing b with
 | nil=>intro _ h;cases h
 | cons _ gs ih=>
  intro x hx;rcases mCn.mp hx with rfl|hx
  ·have ⟨_,_⟩:=hp.1;simp at hf;exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  ·exact ih hp.2 (by simp at hf;omega) x hx
section NProps
variable {b:ℕ}(gs:NCode)(hp:Holds Prior b gs)(hf:b+gs.length<=w)
lemma toNands_dst_range:∀g∈toNands (w:=w) b gs hp hf,b<=g.dst.val/\g.dst.val<b+gs.length:=by
 induction gs generalizing b with
 | nil=>intro _ h;cases h
 | cons _ gs ih=>
  rcases hp with ⟨⟨_,_⟩,hr⟩;intro g hg;rcases mCn.mp hg with rfl|hg
  ·exact ⟨le_rfl,by dsimp[mkN];simp⟩
  ·obtain ⟨h1,h2⟩:=ih hr (by simp at hf;omega) g hg;exact ⟨by omega,by simp;omega⟩
lemma toNands_pairwise_dst:NoDupDst (toNands (w:=w) b gs hp hf):=by
 induction gs generalizing b with
 | nil=>exact List.Pairwise.nil
 | cons _ gs ih=>
  rcases hp with ⟨⟨_,_⟩,hr⟩;dsimp only[NoDupDst,toNands];rw[List.pairwise_cons]
  exact ⟨fun h hh e=>by have:=(toNands_dst_range gs hr (by simp at hf;omega) h hh).1;have:=congrArg Fin.val e;dsimp[mkN] at this;omega,ih hr (by simp at hf;omega)⟩
lemma toQGateList_toRaw(hv:QValid w (toRaw b gs)):TQ (toRaw b gs) hv=(toNands b gs hp hf).map QGate.rnand:=by
 induction gs generalizing b with | nil=>rfl | cons _ gs ih=>rcases hp with ⟨⟨_,_⟩,hr⟩;dsimp only[toRaw,TQ,toQGateList,toNands,mkN,mCs];exact congrArg _ (ih hr (by simp at hf;omega) _)
lemma toQGateList_toRaw_rev(hv:QValid w (toRaw b gs).reverse):TQ ((toRaw b gs).reverse) hv=(toNands b gs hp hf).reverse.map QGate.rnand:=by
 have hv0:=qValid_toRaw (w:=w) gs hp hf;rw[toQGateList_eq rfl hv (fun g hg=>hv0 g (mRv'.mp hg)),toQGateList_reverse,toQGateList_toRaw gs hp hf hv0,mRv]
theorem toNands_runNand_outside(x:Bits w)(q:Fin w)(hq:q.val<b\/b+gs.length<=q.val):runNand (toNands b gs hp hf) x q=x q:=by
 induction gs generalizing b x with
 | nil=>rfl
 | cons _ gs ih=>
  rcases hp with ⟨⟨_,_⟩,hr⟩;change runNand (toNands (b+1) gs hr _) (Nand.write _ x) q=x q
  rw[ih hr (by simp at hf;omega) _ (by simp at hq;omega)];simp[Nand.write,mkN,show q≠⟨b,by simp at hf;omega⟩ from fun e=>by have:=congrArg Fin.val e;dsimp at this;simp at hq;omega]
theorem toNands_runNand_satB(x:Bits w):Holds (SatB (liftBits (runNand (toNands b gs hp hf) x))) b gs:=by
 induction gs generalizing b x with
 | nil=>trivial
 | cons g gs ih=>
  rcases hp with ⟨⟨ha0,hb0⟩,hr⟩;have hf':b+1+gs.length<=w:=by simp at hf;omega
  let ng:Nand w:=mkN g.1 g.2 b (by omega) (by omega) (by omega) ha0 hb0
  let x1:=ng.write x;let y:=runNand (toNands (b+1) gs hr hf') x1;refine ⟨?_,ih hr hf' x1⟩
  have hO (q:Fin w)(hq:q.val<b+1):y q=x1 q:=toNands_runNand_outside gs hr hf' x1 q (Or.inl hq)
  change liftBits y b=1-liftBits y g.1*liftBits y g.2
  rw[liftBits_lt y (by omega),liftBits_lt y (by omega),liftBits_lt y (by omega)]
  change y ng.dst=1-y ng.a*y ng.b;rw[hO ng.dst (by dsimp[ng,mkN];omega),hO ng.a (by dsimp[ng,mkN];omega),hO ng.b (by dsimp[ng,mkN];omega)];simp[x1,Nand.write,Nand.value,ng.a_ne,ng.b_ne]
theorem toNands_runQ(x:Bits w)(hc:∀i:Fin w,b<=i.val->i.val<b+gs.length->x i=0):runQ ((toNands b gs hp hf).map QGate.rnand) (ket x)=ket (runNand (toNands b gs hp hf) x):=
 compile_run _ x (fun g hg=>let ⟨h1,h2⟩:=toNands_dst_range gs hp hf g hg;hc g.dst h1 h2) (toNands_pairwise_dst gs hp hf)
end NProps
end Nands
private lemma revFM{α β:Type}(l:List α)(f:α->List β):(l.flatMap f).reverse=l.reverse.flatMap (fun a=>(f a).reverse):=by
 induction l with | nil=>rfl | cons a l ih=>simp[fC,rA,ih]
private lemma rngRev(m:ℕ):(List.range m).reverse=(List.range m).map (fun i=>m-1-i):=
 List.ext_getElem (by simp) (fun i h1 _=>by simp only[lRv,lRg] at h1;simp only[gRv,gR,gM,lRg])
inductive GateStream:(Env->List RG)->Prop
 | nil:GateStream (fun _=>[])
 | rnand {a b d:Env->ℕ}:Num a->Num b->Num d->GateStream (fun v=>[.rnand (a v) (b v) (d v)])
 | H {q:Env->ℕ}:Num q->GateStream (fun v=>[.H (q v)])
 | T {q:Env->ℕ}:Num q->GateStream (fun v=>[.T (q v)])
 | CNOT {c t:Env->ℕ}:Num c->Num t->GateStream (fun v=>[.CNOT (c v) (t v)])
 | append {f g}:GateStream f->GateStream g->GateStream (fun v=>f v++g v)
 | loop {k:Env->ℕ}{body:Env->List RG}:Num k->GateStream body->GateStream (fun v=>(List.range (k v)).flatMap (fun i=>body (i::v)))
 | comp {f}:GateStream f->(p:Env->Env)->(∀i,Num (fun v=>read i (p v)))->GateStream (fun v=>f (p v))
private abbrev GS:=GateStream
theorem GateStream.rev{f}(hf:GS f):GS (fun v=>(f v).reverse):=by
 induction hf with
 | nil=>exact .nil | rnand ha hb hd=>exact .rnand ha hb hd | H hq=>exact .H hq | T hq=>exact .T hq | CNOT hc ht=>exact .CNOT hc ht
 | append _ _ i1 i2=>convert GateStream.append i2 i1 using 1;funext v;simp[rA]
 | @loop k body hk _ ih=>
  let p:Env->Env:=fun v=>(k v.tail-1-read 0 v)::v.tail
  convert GateStream.loop hk (.comp ih p fun i=>by cases i with | zero=>exact (hk.lift.sub (.const 1)).sub (.var 0) | succ i=>exact (Num.var i).lift) using 1
  funext v;rw[revFM,rngRev,List.flatMap_map];rfl
 | comp _ p hp ih=>exact .comp ih p hp
theorem GateStream.toPrint{f}(hf:GS f):Print (fun v=>(f v).flatMap RawQGate.code):=by
 induction hf with
 | nil=>exact .nil
 | rnand ha hb hd=>simpa[RawQGate.code] using pA (pA (pA (fO (.const 0)) (fO ha)) (fO hb)) (fO hd)
 | H hq=>simpa[RawQGate.code] using pA (fO (.const 1)) (fO hq)
 | T hq=>simpa[RawQGate.code] using pA (fO (.const 2)) (fO hq)
 | CNOT hc ht=>simpa[RawQGate.code] using pA (pA (fO (.const 3)) (fO hc)) (fO ht)
 | append _ _ i1 i2=>convert pA i1 i2 using 1;funext v;simp
 | loop hk _ ih=>convert Print.loopFwd hk ih using 1;funext v;simp[List.flatMap_assoc]
 | comp _ p hp ih=>exact Print.comp ih p hp
structure UBlock(P:Env->Prop)(base:Env->ℕ) where
 code:Env->NCode
 len:Env->ℕ
 len_num:Num len
 len_eq:∀v,(code v).length=len v
 prior:∀v,P v->Holds Prior (base v) (code v)
 stream:GS (fun v=>toRaw (base v) (code v))
private abbrev UB:=UBlock
section UBlocks
variable {P:Env->Prop}{base:Env->ℕ}
def ubEmpty(P:Env->Prop)(base:Env->ℕ):UB P base:=⟨fun _=>[],fun _=>0,.const 0,fun _=>rfl,fun _ _=>trivial,.nil⟩
def ubSingle{a b:Env->ℕ}(ha:Num a)(hb:Num b)(hbase:Num base)(hP:∀v,P v->a v<base v/\b v<base v):UB P base:=
 ⟨fun v=>[(a v,b v)],fun _=>1,.const 1,fun _=>rfl,fun v hv=>⟨hP v hv,trivial⟩,.rnand ha hb hbase⟩
def ubSeq(B₁:UB P base)(B₂:UB P (fun v=>base v+B₁.len v)):UB P base:=
 ⟨fun v=>B₁.code v++B₂.code v,fun v=>B₁.len v+B₂.len v,B₁.len_num.add B₂.len_num,fun v=>by simp[B₁.len_eq,B₂.len_eq],
  fun v hv=>holdsCat.mpr ⟨B₁.prior v hv,by rw[B₁.len_eq];exact B₂.prior v hv⟩,by convert GateStream.append B₁.stream B₂.stream using 1;funext v;rw[toRaw_append,B₁.len_eq]⟩
def ubIter{k stride:Env->ℕ}(hk:Num k)(hs:Num stride)(body:UB (fun u=>P u.tail/\read 0 u<k u.tail) (fun u=>base u.tail+read 0 u*stride u.tail))(hl:∀v i,i<k v->body.len (i::v)=stride v):UB P base:=
 let hlen v i (hi:i<k v):=(body.len_eq (i::v)).trans (hl v i hi)
 ⟨fun v=>(List.range (k v)).flatMap (fun i=>body.code (i::v)),fun v=>k v*stride v,hk.mul hs,fun v=>flatMap_range_length (k v) (stride v) _ (hlen v),
  fun v hv=>(holds_flatMap_range_iff Prior (base v) (k v) (stride v) _ (hlen v)).mpr (fun i hi=>body.prior (i::v) ⟨hv,hi⟩),
  by convert GateStream.loop hk body.stream using 1;funext v;exact toRaw_flatMap_range (base v) (k v) (stride v) _ (hlen v)⟩
def UBlock.weaken{P':Env->Prop}(B:UB P base)(h:∀v,P' v->P v):UB P' base:=⟨B.code,B.len,B.len_num,B.len_eq,fun v hv=>B.prior v (h v hv),B.stream⟩
def UBlock.castBase{base':Env->ℕ}(B:UB P base)(h:∀v,base v=base' v):UB P base':=⟨B.code,B.len,B.len_num,B.len_eq,fun v hv=>by rw[←h v];exact B.prior v hv,by convert B.stream using 1;funext v;rw[h v]⟩
def UBlock.castLen(B:UB P base)(l':Env->ℕ)(hl:Num l')(he:∀v,B.len v=l' v):UB P base:=⟨B.code,l',hl,fun v=>(B.len_eq v).trans (he v),B.prior,B.stream⟩
def UBlock.comp(B:UB P base)(p:Env->Env)(hp:∀i,Num (fun v=>read i (p v))):UB (fun v=>P (p v)) (fun v=>base (p v)):=⟨fun v=>B.code (p v),fun v=>B.len (p v),B.len_num.comp p hp,fun v=>B.len_eq (p v),fun v hv=>B.prior (p v) hv,.comp B.stream p hp⟩
lemma UBlock.satB_single{a b:Env->ℕ}(ha:Num a)(hb:Num b)(hbase:Num base)(hP:∀v,P v->a v<base v/\b v<base v)(w:ℕ->Fin 2)(v:Env):Holds (SatB w) (base v) ((ubSingle ha hb hbase hP).code v)↔w (base v)=1-w (a v)*w (b v):=by simp[ubSingle,Holds,SatB]
lemma UBlock.satB_seq(B₁:UB P base)(B₂:UB P (fun v=>base v+B₁.len v))(w:ℕ->Fin 2)(v:Env):Holds (SatB w) (base v) ((ubSeq B₁ B₂).code v)↔Holds (SatB w) (base v) (B₁.code v)/\Holds (SatB w) (base v+B₁.len v) (B₂.code v):=by simp[ubSeq,holdsCat,B₁.len_eq]
lemma UBlock.satB_iter{k stride:Env->ℕ}(hk:Num k)(hs:Num stride)(body:UB (fun u=>P u.tail/\read 0 u<k u.tail) (fun u=>base u.tail+read 0 u*stride u.tail))(hl:∀v i,i<k v->body.len (i::v)=stride v)(w:ℕ->Fin 2)(v:Env):
  Holds (SatB w) (base v) ((ubIter hk hs body hl).code v)↔∀i<k v,Holds (SatB w) (base v+i*stride v) (body.code (i::v)):=
 holds_flatMap_range_iff (SatB w) (base v) (k v) (stride v) _ (fun i hi=>(body.len_eq (i::v)).trans (hl v i hi))
end UBlocks
structure QBlock where
 gates:Env->List RG
 len:Env->ℕ
 len_num:Num len
 len_eq:∀v,(gates v).length=len v
 stream:GS gates
private abbrev QB:=QBlock
def qEmpty:QB:=⟨fun _=>[],fun _=>0,.const 0,fun _=>rfl,.nil⟩
def qH(q:Env->ℕ)(hq:Num q):QB:=⟨fun v=>[.H (q v)],fun _=>1,.const 1,fun _=>rfl,.H hq⟩
def qT(q:Env->ℕ)(hq:Num q):QB:=⟨fun v=>[.T (q v)],fun _=>1,.const 1,fun _=>rfl,.T hq⟩
def qCNOT(c t:Env->ℕ)(hc:Num c)(ht:Num t):QB:=⟨fun v=>[.CNOT (c v) (t v)],fun _=>1,.const 1,fun _=>rfl,.CNOT hc ht⟩
def qT6(q:Env->ℕ)(hq:Num q):QB:=⟨fun v=>List.replicate 6 (.T (q v)),fun _=>6,.const 6,fun _=>rfl,by have h:=GateStream.T hq;have h2:=h.append h;convert (h2.append h2).append h2 using 1;funext v;rfl⟩
def qUBlock{P:Env->Prop}{base:Env->ℕ}(B:UB P base):QB:=⟨fun v=>toRaw (base v) (B.code v),B.len,B.len_num,fun v=>by simp[B.len_eq],B.stream⟩
def qUBlockRev{P:Env->Prop}{base:Env->ℕ}(B:UB P base):QB:=⟨fun v=>(toRaw (base v) (B.code v)).reverse,B.len,B.len_num,fun v=>by simp[B.len_eq],B.stream.rev⟩
def rawCnotCopy(src dst m:ℕ):List RG:=(List.range m).map (fun i=>RawQGate.CNOT (src+i) (dst+i))
private abbrev RC:=rawCnotCopy
def qCnotCopy(src dst m:Env->ℕ)(hs:Num src)(hd:Num dst)(hm:Num m):QB:=
 ⟨fun v=>RC (src v) (dst v) (m v),m,hm,fun v=>by simp[RC,rawCnotCopy],by
  convert GateStream.loop hm (GateStream.CNOT (hs.lift.add (.var 0)) (hd.lift.add (.var 0))) using 1
  funext v;induction (m v) with | zero=>rfl | succ k ih=>simp only[RC,rawCnotCopy,rgS,mAp,mCs,mNl,fA,fC,fN,aN] at ih ⊢;rw[ih];rfl⟩
def qSeq(B₁ B₂:QB):QB:=⟨fun v=>B₁.gates v++B₂.gates v,fun v=>B₁.len v+B₂.len v,B₁.len_num.add B₂.len_num,fun v=>by simp[B₁.len_eq,B₂.len_eq],.append B₁.stream B₂.stream⟩
def qIter(k stride:Env->ℕ)(hk:Num k)(hs:Num stride)(body:QB)(hl:∀v i,i<k v->body.len (i::v)=stride v):QB:=
 ⟨fun v=>(List.range (k v)).flatMap (fun i=>body.gates (i::v)),fun v=>k v*stride v,hk.mul hs,fun v=>flatMap_range_length (k v) (stride v) _ (fun i hi=>(body.len_eq (i::v)).trans (hl v i hi)),.loop hk body.stream⟩
def QBlock.comp(B:QB)(p:Env->Env)(hp:∀i,Num (fun v=>read i (p v))):QB:=⟨fun v=>B.gates (p v),fun v=>B.len (p v),B.len_num.comp p hp,fun v=>B.len_eq (p v),.comp B.stream p hp⟩
def QBlock.castLen(B:QB)(l':Env->ℕ)(hl:Num l')(he:∀v,B.len v=l' v):QB:=⟨B.gates,l',hl,fun v=>(B.len_eq v).trans (he v),B.stream⟩
def qBennett{P₁ P₂:Env->Prop}{sB:Env->ℕ}(fwd:UB P₁ sB)(inv:UB P₂ sB)(oF oI zB zB' m:Env->ℕ)(hof:Num oF)(hoi:Num oI)(hz:Num zB)(hz':Num zB')(hm:Num m):QB:=
 qSeq (qSeq (qSeq (qUBlock fwd) (qCnotCopy oF zB' m hof hz' hm)) (qUBlockRev fwd))
  (qSeq (qSeq (qSeq (qUBlock inv) (qCnotCopy oI zB m hoi hz hm)) (qUBlockRev inv)) (qSeq (qCnotCopy zB' zB m hz' hz hm) (qCnotCopy zB zB' m hz hz' hm)))
def QBlock.toProgram(B:QB)(anc out:Env->ℕ)(ho:∀n,out [n]<n+anc [n])(hv:∀n,QV (n+anc [n]) (B.gates [n]))(n:ℕ):Program QGate n:=
 ⟨anc [n],⟨out [n],ho n⟩,TQ (B.gates [n]) (hv n)⟩
theorem QBlock.toProgram_uniform(B:QB){anc out:Env->ℕ}(ha:Num anc)(ho:Num out)(hlt:∀n,out [n]<n+anc [n])(hv:∀n,QV (n+anc [n]) (B.gates [n])):
  Uniform (B.toProgram anc out hlt hv) QGate.code:=by
 have hp:Print (fun v=>F (anc v)++F (out v)++F (B.len v)++(B.gates v).flatMap RawQGate.code):=pA (pA (pA (fO ha) (fO ho)) (fO B.len_num)) B.stream.toPrint
 unfold Uniform;convert Lang.render hp using 1;funext n;simp only[QBlock.toProgram,Program.code,toQGateList_length,B.len_eq,toQGateList_code]
theorem QBlock.toProgram_polySize(B:QB){anc out:Env->ℕ}(ha:Num anc)(ho:Num out)(hlt:∀n,out [n]<n+anc [n])(hv:∀n,QV (n+anc [n]) (B.gates [n])):
  PolySize (B.toProgram anc out hlt hv):=SizeBd.uniform_polySize _ QGate.code (B.toProgram_uniform ha ho hlt hv)
section Quantum
variable {w:ℕ}
@[simp] lemma runQ_nil(ψ:Amp w):runQ [] ψ=ψ:=rfl
@[simp] lemma runQ_cons(g:QGate w)(gs:List (QGate w))(ψ:Amp w):runQ (g::gs) ψ=runQ gs (g.mat.mulVec ψ):=rfl
lemma runQ_append(gs₁ gs₂:List (QGate w))(ψ:Amp w):runQ (gs₁++gs₂) ψ=runQ gs₂ (runQ gs₁ ψ):=List.foldl_append
section Lin
variable (gs:List (QGate w))
lemma runQ_add(ψ₁ ψ₂:Amp w):runQ gs (ψ₁+ψ₂)=runQ gs ψ₁+runQ gs ψ₂:=by induction gs generalizing ψ₁ ψ₂ with | nil=>rfl | cons g gs ih=>simp only[runQ_cons,Matrix.mulVec_add,ih]
lemma runQ_smul(c:ℂ)(ψ:Amp w):runQ gs (c•ψ)=c•runQ gs ψ:=by induction gs generalizing ψ with | nil=>rfl | cons g gs ih=>simp only[runQ_cons,Matrix.mulVec_smul,ih]
lemma runQ_sum{α:Type}(s:Finset α)(f:α->Amp w):runQ gs (∑ i∈s,f i)=∑ i∈s,runQ gs (f i):=by
 classical
 induction s using Finset.induction with | empty=>simpa using runQ_smul gs 0 (0:Amp w) | insert a s ha ih=>rw[Finset.sum_insert ha,runQ_add,ih,Finset.sum_insert ha]
lemma amp_eq_sum_ket(ψ:Amp w):ψ=∑ x:Bits w,ψ x•ket x:=by
 classical
 funext y;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ket];rw[sES y (fun x _ hx=>by simp[Ne.symm hx]) (by simp)];simp
lemma runQ_ket_expand(ψ:Amp w)(y:Bits w):runQ gs ψ y=∑ x:Bits w,ψ x*runQ gs (ket x) y:=by
 conv_lhs=>rw[amp_eq_sum_ket ψ]
 rw[runQ_sum];simp only[runQ_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
lemma runQ_support(ψ:Amp w)(y:Bits w)(hy:runQ gs ψ y≠0):∃x:Bits w,ψ x≠0/\runQ gs (ket x) y≠0:=by
 rw[runQ_ket_expand] at hy;by_contra hall;push Not at hall;apply hy;refine sEZ fun x _=>?_;by_cases hx:ψ x=0 <;> simp[hx,hall]
end Lin
private lemma mvKet(M:Matrix (Bits w) (Bits w) ℂ)(x y:Bits w):M.mulVec (ket x) y=M y x:=by
 classical
 simp[Matrix.mulVec,dotProduct,ket]
lemma rnand_mulVec(g:Nand w)(ψ:Amp w)(y:Bits w):(QGate.rnand g).mat.mulVec ψ y=ψ (g.toggle y):=by
 classical
 simp only[Matrix.mulVec,dotProduct,QGate.mat,Matrix.of_apply,ket,Nand.perm]
 rw[sES (g.toggle y) (fun x _ hx=>by simp[show y≠g.toggle x from fun h=>hx (by rw[h,g.toggle_involutive])]) (by simp)];simp[g.toggle_involutive y]
theorem runQ_rnand_reverse_cancel(C:List (Nand w))(ψ:Amp w):runQ (C.reverse.map QGate.rnand) (runQ (C.map QGate.rnand) ψ)=ψ:=by
 induction C generalizing ψ with | nil=>rfl | cons g gs ih=>simp only[mCs,mNl,rC,mAp,runQ_cons,runQ_append,runQ_nil];rw[ih];funext y;rw[rnand_mulVec,rnand_mulVec,g.toggle_involutive]
private lemma eqUpd{x y:Bits w}{q:Fin w}{b:Fin 2}:y=upd x q b↔(∀j,j≠q->y j=x j)/\y q=b:=
 ⟨fun h=>⟨fun j hj=>by rw[h,uN hj],by rw[h,uS]⟩,fun ⟨h1,h2⟩=>funext fun j=>if hj:j=q then by subst hj;rw[uS,h2] else by rw[uN hj];exact h1 j hj⟩
private lemma onQKet(q:Fin w)(M:Matrix (Fin 2) (Fin 2) ℂ)(x:Bits w):(onQubit q M).mulVec (ket x)=M 0 (x q)•ket (upd x q 0)+M 1 (x q)•ket (upd x q 1):=by
 classical
 funext y;rw[mvKet];simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,ket,eqUpd]
 change (if ∀j,j≠q->y j=x j then M (y q) (x q) else 0)=_
 by_cases hoff:∀j,j≠q->y j=x j
 ·rw[ite_eq_left hoff];simp only[eq_true hoff,true_and];generalize y q=a;fin_cases a <;> simp
 ·rw[ite_eq_right hoff];simp[eq_false hoff]
theorem QGate.cnot_ket{c t:Fin w}(hne:c≠t)(x:Bits w):(QGate.CNOT c t).mat.mulVec (ket x)=ket (upd x t (x t+x c)):=by
 classical
 funext y;rw[mvKet];simp only[ket,eqUpd];change controlled c t matX y x=_;simp only[controlled,Matrix.of_apply,hne,↓reduceIte]
 by_cases hoff:∀j,j≠t->y j=x j
 ·have hyx:y=x↔y t=x t:=⟨fun h=>congrFun h t,fun ht=>funext fun j=>if hj:j=t then hj▸ht else hoff j hj⟩
  rw[ite_eq_left hoff];simp only[eq_true hoff,true_and,hoff c hne,hyx];generalize y t=a;generalize x t=b;generalize x c=d;fin_cases a <;> fin_cases b <;> fin_cases d <;> simp[matX]
 ·rw[ite_eq_right hoff];simp[eq_false hoff,show y≠x from fun h=>hoff fun j _=>congrFun h j]
theorem QGate.H_ket(q:Fin w)(x:Bits w):(QGate.H q).mat.mulVec (ket x)=(1/(Real.sqrt 2:ℂ))•(ket (upd x q 0)+(if x q=0 then (1:ℂ) else -1)•ket (upd x q 1)):=by
 change (onQubit q matH).mulVec (ket x)=_;rw[onQKet];funext y;rcases (by decide:∀a:Fin 2,a=0\/a=1) (x q) with h|h <;> (simp[h,matH,div_eq_mul_inv];ring)
theorem QGate.T_ket(q:Fin w)(x:Bits w):(QGate.T q).mat.mulVec (ket x)=(if x q=0 then (1:ℂ) else omega)•ket x:=by
 change (onQubit q matT).mulVec (ket x)=_;rw[onQKet];have hu:=Function.update_eq_self q x;rcases (by decide:∀a:Fin 2,a=0\/a=1) (x q) with h|h <;> (simp[h,matT];rw[←h,hu])
theorem QGate.T6_ket(q:Fin w)(x:Bits w):runQ (List.replicate 6 (QGate.T q)) (ket x)=(if x q=0 then (1:ℂ) else -Complex.I)•ket x:=by
 have om6:omega^6=-Complex.I:=by
  have h2:omega^2=Complex.I:=by rw[omega,div_pow,show (Real.sqrt 2:ℂ)^2=2 by exact_mod_cast Real.sq_sqrt (by norm_num:(0:ℝ)<=2)];have:(Real.sqrt 2:ℂ)≠0:=(by exact_mod_cast (Real.sqrt_pos.2 (by norm_num:(0:ℝ)<2)).ne');field_simp;linear_combination Complex.I_sq
  rw[show (6:ℕ)=2*3 by rfl,pow_mul,h2];linear_combination Complex.I*Complex.I_sq
 simp only[List.replicate,runQ_cons,runQ_nil,QGate.T_ket,Matrix.mulVec_smul,smul_smul];split_ifs <;> [simp;(rw[show omega*omega*omega*omega*omega*omega=omega^6 by ring,om6])]
end Quantum
def toNatWord:Word->ℕ:=List.foldr (fun b acc=>2*acc+bif b then 1 else 0) 0
def readNat(v:ℕ->Fin 2)(b:ℕ):ℕ->ℕ
 | 0=>0 | m+1=>(v b).val+2*readNat v (b+1) m
lemma readNat_succ_right(v:ℕ->Fin 2)(b m:ℕ):readNat v b (m+1)=readNat v b m+(v (b+m)).val*2^m:=by
 induction m generalizing b with | zero=>simp[readNat] | succ m ih=>rw[readNat,ih (b+1),readNat,pow_succ,show b+1+m=b+(m+1) by omega];ring
lemma readNat_lt(v:ℕ->Fin 2)(b m:ℕ):readNat v b m<2^m:=by
 induction m generalizing b with | zero=>simp[readNat] | succ m ih=>simp only[readNat,pow_succ];have:=(v b).isLt;have:=ih (b+1);omega
lemma readNat_bit(v:ℕ->Fin 2)(b m i:ℕ)(hi:i<m):(readNat v b m/2^i) % 2=(v (b+i)).val:=by
 induction m generalizing b i with
 | zero=>omega
 | succ m ih=>
  cases i with
  | zero=>simp only[readNat,pow_zero,Nat.div_one,Nat.add_zero];have:=(v b).isLt;omega
  | succ i=>rw[readNat,pow_succ',←Nat.div_div_eq_div_mul,show ((v b).val+2*readNat v (b+1) m)/2=readNat v (b+1) m from by have:=(v b).isLt;omega,ih (b+1) i (by omega),show b+1+i=b+(i+1) by omega]
lemma readNat_congr{v₁ v₂:ℕ->Fin 2}{b m:ℕ}(h:∀i<m,v₁ (b+i)=v₂ (b+i)):readNat v₁ b m=readNat v₂ b m:=by
 induction m generalizing b with | zero=>rfl | succ m ih=>rw[readNat,readNat,show v₁ b=v₂ b from by simpa using h 0 (Nat.zero_lt_succ m),ih (fun i hi=>by simpa only[Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) (by omega))]
theorem readNat_eq_toNatWord(v:ℕ->Fin 2)(x:Word)(b:ℕ)(h:∀i<x.length,v (b+i)=if x[i]! then 1 else 0):readNat v b x.length=toNatWord x:=by
 induction x generalizing b with
 | nil=>rfl
 | cons c xs ih=>
  rw[lK,readNat,toNatWord,List.foldr_cons,←toNatWord]
  have h0:=h 0 (Nat.zero_lt_succ _);simp only[Nat.add_zero,List.getElem!_cons_zero] at h0
  rw[h0,ih (b+1) (fun i hi=>by simpa only[Nat.add_assoc,Nat.add_comm 1 i,List.getElem!_cons_succ] using h (i+1) (by rw[lK];omega))]
  cases c <;> simp;omega
def natBit(a i:ℕ):Fin 2:=if (a/2^i) % 2=1 then 1 else 0
section Slices
variable {w:ℕ}
def readBus(x:Bits w)(b m:ℕ):ℕ:=readNat (liftBits x) b m
def readSlice(x:Bits w)(b m:ℕ):Fin m->Fin 2:=fun i=>liftBits x (b+i.val)
def writeSlice(b m:ℕ)(f:Fin m->Fin 2)(x:Bits w):Bits w:=fun q=>if h:b<=q.val/\q.val<b+m then f ⟨q.val-b,by omega⟩ else x q
def writeNat(b m a:ℕ)(x:Bits w):Bits w:=writeSlice b m (fun i=>natBit a i.val) x
private abbrev RS:=@readSlice
private abbrev WS:=@writeSlice
lemma readSlice_writeSlice{b m:ℕ}(hf:b+m<=w)(f:Fin m->Fin 2)(x:Bits w):RS (WS b m f x) b m=f:=
 funext fun i=>by simp only[RS,readSlice,liftBits_lt _ (show b+i.val<w by omega),WS,writeSlice,dite_eq_left (show b<=b+i.val/\b+i.val<b+m by omega)];congr 1;exact Fin.ext (by dsimp;omega)
lemma writeSlice_outside{b m:ℕ}(f:Fin m->Fin 2)(x:Bits w)(q:Fin w)(hq:q.val<b\/b+m<=q.val):WS b m f x q=x q:=
 dite_eq_right (show ¬(b<=q.val/\q.val<b+m) by omega)
private lemma rsWSDisj{b₁ m₁ b₂ m₂:ℕ}(h2:b₂+m₂<=w)(hd:b₁+m₁<=b₂\/b₂+m₂<=b₁)(f:Fin m₁->Fin 2)(x:Bits w):RS (WS b₁ m₁ f x) b₂ m₂=RS x b₂ m₂:=
 funext fun i=>by simp only[RS,readSlice,liftBits_lt _ (show b₂+i.val<w by omega)];exact writeSlice_outside f x ⟨b₂+i.val,by omega⟩ (by dsimp;omega)
theorem readBus_writeNat{b m a:ℕ}(hf:b+m<=w)(x:Bits w):readBus (writeNat b m a x) b m=a % 2^m:=by
 induction m with
 | zero=>simp[readBus,readNat,Nat.mod_one]
 | succ m ih=>
  rw[readBus,readNat_succ_right,readNat_congr (v₂:=liftBits (writeNat b m a x)) (fun i hi=>by simp only[liftBits_lt _ (show b+i<w by omega),writeNat,writeSlice,dite_eq_left (show b<=b+i/\b+i<b+(m+1) by omega),dite_eq_left (show b<=b+i/\b+i<b+m by omega)])]
  rw[←readBus,ih (by omega),show (liftBits (writeNat b (m+1) a x) (b+m)).val=(a/2^m) % 2 from by simp only[liftBits_lt _ (show b+m<w by omega),writeNat,writeSlice,dite_eq_left (show b<=b+m/\b+m<b+(m+1) by omega),natBit,show b+m-b=m by omega];rcases (by omega:(a/2^m) % 2=0\/(a/2^m) % 2=1) with h|h <;> simp[h],
   pow_succ,Nat.mul_comm ((a/2^m) % 2),←Nat.mod_mul_right_div_self,←Nat.mod_mod_of_dvd a (dvd_mul_right (2^m) 2),Nat.mod_add_div]
theorem writeNat_readBus{b m:ℕ}(x:Bits w):writeNat b m (readBus x b m) x=x:=
 funext fun q=>by
  simp only[writeNat,writeSlice];split_ifs with h
  ·have hb:=readNat_bit (liftBits x) b m (q.val-b) (by omega)
   rw[show b+(q.val-b)=q.val by omega,liftBits_lt x q.isLt,show (⟨q.val,q.isLt⟩:Fin w)=q from Fin.ext rfl] at hb
   simp only[natBit,readBus,hb];generalize x q=c;fin_cases c <;> rfl
  ·rfl
def flipConst(tgt m:ℕ)(b:Fin m->Fin 2)(x:Bits w):Bits w:=fun q=>if h:tgt<=q.val/\q.val<tgt+m then x q+b ⟨q.val-tgt,by omega⟩ else x q
private abbrev FC:=@flipConst
private lemma fcZero{t m:ℕ}(b:Fin m->Fin 2)(x:Bits w)(hz:∀q:Fin w,t<=q.val->q.val<t+m->x q=0):FC t m b x=WS t m b x:=
 funext fun q=>by simp only[FC,flipConst,WS,writeSlice];split_ifs with h <;> first | (rw[hz q h.1 h.2,zero_add]) | rfl
private lemma fcSelf{t m:ℕ}(x:Bits w)(hf:t+m<=w):FC t m (RS x t m) x=WS t m (fun _=>0) x:=
 funext fun q=>by simp only[FC,flipConst,WS,writeSlice,RS,readSlice];split_ifs with h <;> first | (rw[liftBits_lt _ (by omega),show (⟨t+(q.val-t),_⟩:Fin w)=q from Fin.ext (by dsimp;omega)];exact (by decide:∀a:Fin 2,a+a=0) (x q)) | rfl
lemma qValid_cnotCopy{s d m:ℕ}(hs:s+m<=w)(hd:d+m<=w):QValid w (RC s d m):=fun g hg=>by
 obtain ⟨i,hi,rfl⟩:=mMp.mp hg;rw[List.mem_range] at hi;exact ⟨by omega,by omega⟩
theorem cnotCopy_ket{s d m:ℕ}(hs:s+m<=w)(hd:d+m<=w)(hdj:s+m<=d\/d+m<=s)(x:Bits w)(hv:QValid w (RC s d m)):
  runQ (TQ (RC s d m) hv) (ket x)=ket (FC d m (RS x s m) x):=by
 induction m with
 | zero=>simp only[RC,rawCnotCopy,List.range_zero,mNl,TQ,toQGateList,runQ_nil];congr 1;funext q;simp[FC,flipConst]
 | succ m ih=>
  have heq:RC s d (m+1)=RC s d m++[.CNOT (s+m) (d+m)]:=by simp[RC,rawCnotCopy,rgS]
  have hv':QValid w (RC s d m++[.CNOT (s+m) (d+m)]):=heq▸hv
  rw[toQGateList_eq heq hv hv',toQGateList_append,runQ_append,ih (by omega) (by omega) (by omega) (fun g hg=>hv' g (mAL _ hg))]
  simp only[TQ,toQGateList,RawQGate.toQGate,runQ_cons,runQ_nil];rw[QGate.cnot_ket (fun e=>by have:=congrArg Fin.val e;dsimp at this;omega)];congr 1;funext q
  by_cases hm:q.val=d+m
  ·rw[show q=⟨d+m,by omega⟩ from Fin.ext hm,uS];simp only[FC,flipConst,RS,readSlice,dite_eq_right (show ¬(d<=d+m/\d+m<d+m) by omega),dite_eq_right (show ¬(d<=s+m/\s+m<d+m) by omega),dite_eq_left (show d<=d+m/\d+m<d+(m+1) by omega),show d+m-d=m by omega];rw[liftBits_lt x (by omega)]
  ·rw[uN (fun e=>hm (congrArg Fin.val e))];simp only[FC,flipConst,RS,readSlice];split_ifs <;> first | rfl | omega
def NandDisjoint(lo hi:ℕ)(C:List (Nand w)):Prop:=∀g∈C,¬(lo<=g.a.val/\g.a.val<hi)/\¬(lo<=g.b.val/\g.b.val<hi)/\¬(lo<=g.dst.val/\g.dst.val<hi)
private abbrev ND:=NandDisjoint (w:=w)
def bennettStep(C:List (Nand w))(s t m:ℕ)(hv:QV w (RC s t m)):List (QGate w):=C.map QGate.rnand++TQ (RC s t m) hv++C.reverse.map QGate.rnand
private lemma rnFC{t m:ℕ}(b:Fin m->Fin 2)(C:List (Nand w))(hd:ND t (t+m) C)(z:Bits w):runQ (C.map QGate.rnand) (ket (FC t m b z))=ket (FC t m b (C.foldl (fun v g=>g.toggle v) z)):=by
 induction C generalizing z with
 | nil=>rfl
 | cons g gs ih=>
  have hg:=hd g mCS;simp only[mCs,runQ_cons,QGate.rnand_ket,List.foldl_cons]
  have ht:g.toggle (FC t m b z)=FC t m b (g.toggle z):=funext fun q=>by
   by_cases hq:q=g.dst
   ·subst hq;simp only[Nand.toggle,Nand.value,uS,FC,flipConst,dite_eq_right hg.1,dite_eq_right hg.2.1,dite_eq_right hg.2.2]
   ·simp only[Nand.toggle,uN hq,FC,flipConst]
  rw[ht,ih (fun h hh=>hd h (mCM _ hh))]
private lemma rnFold(C:List (Nand w))(z:Bits w):runQ (C.map QGate.rnand) (ket z)=ket (C.foldl (fun v g=>g.toggle v) z):=by
 induction C generalizing z with | nil=>rfl | cons g gs ih=>simp only[mCs,runQ_cons,QGate.rnand_ket,List.foldl_cons,ih]
theorem bennett_uncompute{s t m:ℕ}(C:List (Nand w))(once:NoDupDst C)(hdj:ND t (t+m) C)
  (hs:s+m<=w)(ht:t+m<=w)(hcp:s+m<=t\/t+m<=s)(hv:QV w (RC s t m))(x:Bits w)(hc:∀g∈C,x g.dst=0):
  runQ (bennettStep C s t m hv) (ket x)=ket (FC t m (RS (runNand C x) s m) x):=by
 have hback:C.reverse.foldl (fun v g=>g.toggle v) (runNand C x)=x:=by
  have hy:=congrFun (show ket (C.reverse.foldl (fun v g=>g.toggle v) (runNand C x))=ket x by rw[←rnFold,←compile_run C x hc once,runQ_rnand_reverse_cancel]) x
  simp only[ket,↓reduceIte] at hy;split_ifs at hy with he <;> first | exact he.symm | exact absurd hy zero_ne_one
 rw[bennettStep,runQ_append,runQ_append,compile_run C x hc once,cnotCopy_ket hs ht hcp _ hv,rnFC _ C.reverse (fun g hg=>hdj g (mRv'.mp hg)),hback]
theorem bennett_bijection_ket{z z' oF oI m:ℕ}(Cf Ci:List (Nand w))(of:NoDupDst Cf)(oi:NoDupDst Ci)(df:ND z' (z'+m) Cf)(di:ND z (z+m) Ci)
  (hid:∀g∈Ci,¬(z'<=g.dst.val/\g.dst.val<z'+m))(hz:z+m<=w)(hz':z'+m<=w)(hof:oF+m<=w)(hoi:oI+m<=w)(hzz':z+m<=z'\/z'+m<=z)(hfz':oF+m<=z'\/z'+m<=oF)(hiz:oI+m<=z\/z+m<=oI)
  (x:Bits w)(hcz':∀q:Fin w,z'<=q.val->q.val<z'+m->x q=0)(hcf:∀g∈Cf,x g.dst=0)(hci:∀g∈Ci,x g.dst=0)
  (hinv:RS (runNand Ci (WS z' m (RS (runNand Cf x) oF m) x)) oI m=RS x z m):
  runQ (bennettStep Cf oF z' m (qValid_cnotCopy hof hz')++(bennettStep Ci oI z m (qValid_cnotCopy hoi hz)++
    (TQ (RC z' z m) (qValid_cnotCopy hz' hz)++TQ (RC z z' m) (qValid_cnotCopy hz hz')))) (ket x)=ket (WS z m (RS (runNand Cf x) oF m) x):=by
 let f:=RS (runNand Cf x) oF m;let x1:=WS z' m f x;let x2:=WS z m (fun _=>0) x1
 rw[runQ_append,bennett_uncompute Cf of df hof hz' hfz' _ x hcf,fcZero f x hcz',
  runQ_append,bennett_uncompute Ci oi di hoi hz hiz _ x1 (fun g hg=>by have:=hid g hg;dsimp only[x1];rw[writeSlice_outside f x g.dst (by omega)];exact hci g hg),hinv,
  ←rsWSDisj hz hzz'.symm f x,fcSelf x1 hz,runQ_append,cnotCopy_ket hz' hz hzz'.symm x2 _,
  rsWSDisj hz' hzz' (fun _=>0) x1,readSlice_writeSlice hz' f x,fcZero f x2 (fun q h1 h2=>by simp only[x2,WS,writeSlice,dite_eq_left (And.intro h1 h2)]),
  cnotCopy_ket hz hz' hzz' _ _,readSlice_writeSlice hz f x2]
 congr 1;funext q;simp only[FC,flipConst,x2,x1,WS,writeSlice];split_ifs <;> first | rfl | omega | (rw[hcz' q (by omega) (by omega)];exact (by decide:∀a:Fin 2,a+a=0) _)
end Slices
section BlockDiag
variable {w:ℕ}
def PreservesCtrl(S:Fin w->Prop):QGate w->Prop
 | .rnand g=>¬S g.dst | .H q=>¬S q | .T q=>¬S q | .CNOT _ t=>¬S t
def SameOn(S:Fin w->Prop)(x y:Bits w):Prop:=∀q:Fin w,S q->x q=y q
private abbrev PC':=@PreservesCtrl
private abbrev SO:=@SameOn
abbrev CleanAct(Act:Fin w->Prop)(gs:List (QGate w))(ψ:Amp w):Prop:=(∀g∈gs,PC' (fun q=>¬Act q) g)/\(∀x:Bits w,ψ x≠0->∀q,Act q->x q=0)
lemma toQGateList_preservesCtrl(Act:ℕ->Prop)(gs:List RG)(hv:QV w gs)(hact:∀g∈gs,g.WritesTo Act):∀qg∈TQ gs hv,PC' (fun q=>¬Act q.val) qg:=by
 induction gs with
 | nil=>intro _ h;cases h
 | cons g gs ih=>
  intro qg hqg;rcases mCn.mp hqg with rfl|hqg
  ·have hw:=hact g mCS;cases g <;> simpa[RawQGate.toQGate,RawQGate.WritesTo,PC',PreservesCtrl] using hw
  ·exact ih _ (fun x hx=>hact x (mCM _ hx)) qg hqg
noncomputable def probEvent(E:Bits w->Prop)[DecidablePred E](ψ:Amp w):ℝ:=∑ y:Bits w,if E y then nSq (ψ y) else 0
private noncomputable abbrev PE:=@probEvent
lemma probOne_eq_probEvent(q:Fin w)(ψ:Amp w):probOne q ψ=PE (fun y=>y q=1) ψ:=rfl
lemma probEvent_mono{E₁ E₂:Bits w->Prop}[DecidablePred E₁][DecidablePred E₂](h:∀y,E₁ y->E₂ y)(ψ:Amp w):PE E₁ ψ<=PE E₂ ψ:=
 sLS fun y _=>by by_cases h1:E₁ y <;> [simp[h1,h y h1];(simp only[h1,↓reduceIte];split_ifs <;> simp[nNN])]
lemma gate_mat_block_diag{S:Fin w->Prop}{g:QGate w}(hg:PC' S g){x y:Bits w}(hne:¬SO S x y):g.mat y x=0:=by
 cases g with
 | rnand ng=>simp[QGate.mat,ket,show y≠ng.perm x from fun he=>hne fun q hq=>by rw[he,show ng.perm x=ng.toggle x from rfl,Nand.toggle,uN (fun (e:q=ng.dst)=>hg (e▸hq))]]
 | H q | T q=>exact ite_eq_right fun hoff=>hne fun j hj=>(hoff j fun e=>hg (e▸hj)).symm
 | CNOT c t=>
  simp only[QGate.mat,Gate.mat,controlled,Matrix.of_apply];have hyx:y≠x:=fun he=>hne (he▸fun _ _=>rfl)
  by_cases hct:c=t <;> [simp[hct,hyx];(by_cases hyc:y c=0 <;> [simp[hct,hyc,hyx];(simp only[hct,hyc,↓reduceIte];exact ite_eq_right fun hoff=>hne fun j hj=>(hoff j fun e=>hg (e▸hj)).symm)])]
theorem runQ_preserves_ctrl(S:Fin w->Prop)(gs:List (QGate w))(hgs:∀g∈gs,PC' S g)(x y:Bits w)(hy:runQ gs (ket x) y≠0):SO S x y:=by
 induction gs generalizing x with
 | nil=>have he:y=x:=(by by_contra h;simp[ket,h] at hy);exact fun q _=>congrFun he.symm q
 | cons g gs ih=>
  obtain ⟨z,hz1,hz2⟩:=runQ_support gs (g.mat.mulVec (ket x)) y hy
  have hxz:SO S x z:=by by_contra hc;rw[mvKet,gate_mat_block_diag (hgs g mCS) hc] at hz1;exact hz1 rfl
  exact fun q hq=>(hxz q hq).trans (ih (fun h hh=>hgs h (mCM _ hh)) z hz2 q hq)
section BD
variable (E:Bits w->Prop)[DecidablePred E]
lemma probEvent_ket(x:Bits w):PE E (ket x)=if E x then 1 else 0:=by
 classical
 unfold PE probEvent;rw[sES x (fun y _ hy=>by simp[ket,hy]) (by simp)];simp[ket]
lemma probEvent_nonneg(ψ:Amp w):0<=PE E ψ:=Finset.sum_nonneg fun y _=>by split_ifs <;> simp[nNN]
lemma probEvent_add_compl(ψ:Amp w):PE E ψ+PE (fun y=>¬E y) ψ=∑ y:Bits w,nSq (ψ y):=by
 unfold PE probEvent;rw[←Finset.sum_add_distrib];exact sCg rfl fun y _=>by by_cases h:E y <;> simp[h]
variable (Act:Fin w->Prop)[DecidablePred Act](gs:List (QGate w))(ψ:Amp w)
theorem block_diag_prob(h:CleanAct Act gs ψ):PE E (runQ gs ψ)=∑ x:Bits w,nSq (ψ x)*PE E (runQ gs (ket x)):=by
 let x0:Bits w->Bits w:=fun y q=>if Act q then 0 else y q
 have hu:∀x y,ψ x≠0->runQ gs (ket x) y≠0->x=x0 y:=fun x y hx hy=>funext fun q=>by
  by_cases hq:Act q <;> [simp[x0,hq,h.2 x hx q hq];simp[x0,hq,runQ_preserves_ctrl (fun q=>¬Act q) gs h.1 x y hy q hq]]
 have hpt:∀y,nSq (runQ gs ψ y)=∑ x,nSq (ψ x)*nSq (runQ gs (ket x) y):=fun y=>by
  have h0:∀x,x≠x0 y->ψ x*runQ gs (ket x) y=0:=fun x hne=>by by_contra hc;exact hne (hu x y (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc))
  rw[runQ_ket_expand,sES (x0 y) (fun x _ hne=>h0 x hne) (by simp),map_mul,sES (x0 y) (fun x _ hne=>by rw[←map_mul,h0 x hne,map_zero]) (by simp)]
 unfold PE probEvent;simp_rw[hpt,Finset.mul_sum];rw[Finset.sum_comm];exact sCg rfl fun y _=>by split_ifs <;> simp
theorem block_diag_prob_ge(P:Bits w->Prop)[DecidablePred P](p:ℝ)(h:CleanAct Act gs ψ)(hb:∀x,ψ x≠0->P x->p<=PE E (runQ gs (ket x))):p*PE P ψ<=PE E (runQ gs ψ):=by
 rw[block_diag_prob E Act gs ψ h,PE,probEvent,Finset.mul_sum];refine sLS fun x _=>?_;by_cases hx:ψ x=0
 ·simp[hx]
 ·split_ifs with hP <;> [(rw[mul_comm p];exact mul_le_mul_of_nonneg_left (hb x hx hP) (nNN _));(rw[mul_zero];exact mul_nonneg (nNN _) (probEvent_nonneg E _))]
theorem block_diag_prob_le(P:Bits w->Prop)[DecidablePred P](p:ℝ)(h:CleanAct Act gs ψ)(hb:∀x,ψ x≠0->PE E (runQ gs (ket x))<=(if P x then p else 0)):PE E (runQ gs ψ)<=p*PE P ψ:=by
 rw[block_diag_prob E Act gs ψ h,PE,probEvent,Finset.mul_sum];refine sLS fun x _=>?_;by_cases hx:ψ x=0
 ·simp[hx]
 ·have h':=hb x hx;split_ifs at h' ⊢ <;> [(rw[mul_comm p];exact mul_le_mul_of_nonneg_left h' (nNN _));(rw[mul_zero];exact mul_nonpos_of_nonneg_of_nonpos (nNN _) h')]
theorem block_diag_prob_zero(h:CleanAct Act gs ψ)(hz:∀x,ψ x≠0->PE E (runQ gs (ket x))=0):PE E (runQ gs ψ)=0:=
 le_antisymm (by simpa using block_diag_prob_le E Act gs ψ (fun _=>True) 0 h (fun x hx=>by simp[hz x hx])) (probEvent_nonneg E _)
end BD
theorem probEvent_split_ctrl(S:Fin w->Prop)(gs:List (QGate w))(hgs:∀g∈gs,PC' S g)(P Q:Bits w->Prop)[DecidablePred P][DecidablePred Q]
  (hP:∀x y,SO S x y->(P x↔P y))(x:Bits w):PE (fun y=>P y/\Q y) (runQ gs (ket x))=if P x then PE Q (runQ gs (ket x)) else 0:=by
 unfold PE probEvent;split_ifs with hPx
 ·refine sCg rfl fun y _=>?_;by_cases hy:runQ gs (ket x) y=0 <;> [simp[hy];simp[(hP x y (runQ_preserves_ctrl S gs hgs x y hy)).mp hPx]]
 ·refine sEZ fun y _=>?_;by_cases hy:runQ gs (ket x) y=0 <;> [simp[hy];simp[show ¬P y from fun hp=>hPx ((hP x y (runQ_preserves_ctrl S gs hgs x y hy)).mpr hp)]]
theorem block_diag_prob_classical{b:ℕ}(gs:NCode)(hp:Holds Prior b gs)(hf:b+gs.length<=w)(ψ:Amp w)(E:Bits w->Prop)[DecidablePred E]
  (hc:∀x:Bits w,ψ x≠0->∀q:Fin w,b<=q.val->q.val<b+gs.length->x q=0):PE E (runQ ((toNands b gs hp hf).map QGate.rnand) ψ)=PE (fun x=>E (runNand (toNands b gs hp hf) x)) ψ:=by
 let Act:Fin w->Prop:=fun q=>b<=q.val/\q.val<b+gs.length
 rw[block_diag_prob E Act _ ψ ⟨fun g hg=>by obtain ⟨ng,hng,rfl⟩:=mMp.mp hg;simpa[PC',PreservesCtrl,Act] using toNands_dst_range gs hp hf ng hng,fun x hx q hq=>hc x hx q hq.1 hq.2⟩]
 change ∑ x,nSq (ψ x)*PE E _=∑ x,if E _ then nSq (ψ x) else 0;refine sCg rfl fun x _=>?_;by_cases hx:ψ x=0 <;> [simp[hx];(rw[toNands_runQ gs hp hf x (hc x hx),probEvent_ket];split_ifs <;> simp)]
end BlockDiag
end Infra
end Phase1
namespace Phase2
open Finset
open Nat (Coprime totient mul_div_cancel' le_of_dvd gcd_pos_of_pos_right dvd_of_mod_eq_zero div_add_mod mod_lt mul_mod pow_le_pow_right sub_add_cancel mod_eq_of_lt minFac_prime minFac_dvd ordProj_dvd div_pos succ_pos add_mod cast_one cast_add cast_pow cast_sub)
open Real (pi sqrt cos sin mul_self_sqrt sq_sqrt strictAntiOn_cos pi_pos)
open Complex (I normSq exp_mul_I ofReal_cos ofReal_sin ofReal_re ofReal_im add_re add_im mul_re mul_im I_re I_im one_re one_im conj_ofReal I_sq)
open Function (update Injective Bijective update_self update_idem update_of_ne)
open List (length_cons cons_append mem_cons_of_mem)
open Units (val_one val_neg)
open PEqualBQP (Bits)
private abbrev _gR:=Nat.gcd_dvd_right
private abbrev _gL:=Nat.gcd_dvd_left
private lemma _pz {n} (h:n≠0):0<n:=Nat.pos_of_ne_zero h
private abbrev _z0:=ZMod.natCast_eq_zero_iff
private def v2 (n:ℕ):ℕ:=n.factorization 2
private lemma _a (n:ℕ):2^v2 n∣n:=ordProj_dvd n 2
private lemma _b {n t:ℕ} (hn:n≠0):v2 n=t↔2^t∣n/\¬ 2^(t+1)∣n:=by simp only[v2,Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn];omega
private lemma _c {a k:ℕ} (h:a % 2=1):Coprime a (2^k):=
 Coprime.pow_right k (Nat.coprime_comm.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)))
private lemma _d {N x y:ℕ} (hN:N % 2=1) (h:x*y=N):x % 2=1:=by
 have:(x*y) % 2=1:=by rwa[h]
 rw[mul_mod] at this;by_contra hx;rw[show x % 2=0 by omega,zero_mul,Nat.zero_mod] at this;omega
private lemma _e {A p:ℕ} (hp:p.Prime) (hA:A≠0):
  Coprime (p^A.factorization p) (A/p^A.factorization p):=
 Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr λ h=>by
  have hle:A.factorization p+1<=A.factorization p:=(hp.pow_dvd_iff_le_factorization hA).mp
   (by conv_rhs=>rw[<-mul_div_cancel' (ordProj_dvd A p)]
       rw[pow_succ];exact mul_dvd_mul_left _ h)
  omega)
private lemma _f {n:ℕ} (hn:n≠0):(n/2^v2 n) % 2=1:=by
 by_contra h;obtain ⟨k,hk⟩:2∣n/2^v2 n:=by omega
 apply ((_b hn).mp rfl).2;refine ⟨k,?_⟩
 have a:=(mul_div_cancel' (_a n)).symm;rw[hk] at a
 calc n=2^v2 n*(2*k):=a
  _=2^(v2 n+1)*k:=by ring
private lemma _g {a b:ℕ} (ha:a≠0) (hb:b≠0):v2 (a.lcm b)=max (v2 a) (v2 b):=by
 rw[_b (Nat.lcm_ne_zero ha hb)];refine ⟨?_,λ hd=>?_⟩
 . rcases le_total (v2 a) (v2 b) with h | h
   . rw[max_eq_right h];exact (_a b).trans (Nat.dvd_lcm_right a b)
   . rw[max_eq_left h];exact (_a a).trans (Nat.dvd_lcm_left a b)
 . set ma:=a/2^v2 a;set mb:=b/2^v2 b;have c:a∣2^max (v2 a) (v2 b)*(ma*mb):=by
    conv_lhs=>rw[<-mul_div_cancel' (_a a)]
    exact mul_dvd_mul (pow_dvd_pow 2 (le_max_left _ _)) (dvd_mul_right ma mb)
   have d:b∣2^max (v2 a) (v2 b)*(ma*mb):=by
    conv_lhs=>rw[<-mul_div_cancel' (_a b)]
    exact mul_dvd_mul (pow_dvd_pow 2 (le_max_right _ _)) (dvd_mul_left mb ma)
   have f:=(Nat.mul_dvd_mul_iff_left (by positivity:0<2^max (v2 a) (v2 b))).mp
    (by simpa[pow_succ] using hd.trans (Nat.lcm_dvd c d))
   have:(ma*mb) % 2=1:=(by rw[mul_mod,_f ha,_f hb]);omega
private lemma _h {a b:ℕ} (ha:a≠0) (hb:b≠0) (n:v2 a<v2 b):a.lcm b % 2=0/\a∣a.lcm b/2/\¬ (b∣a.lcm b/2):=by
 set r:=a.lcm b;have k:=Nat.lcm_ne_zero ha hb;have c:v2 r=v2 b:=by rw[_g ha hb,max_eq_right (le_of_lt n)]
 have d:2∣r:=by simpa using (pow_dvd_pow 2 (by omega:1<=v2 r)).trans (_a r)
 refine ⟨Nat.dvd_iff_mod_eq_zero.mp d,?_,λ hbd=>?_⟩
 . set ma:=a/2^v2 a;set mr:=r/2^v2 r;have f:a=2^v2 a*ma:=(mul_div_cancel' (_a a)).symm;have g:r=2^v2 r*mr:=(mul_div_cancel' (_a r)).symm;have l:r/2=2^(v2 b-1)*mr:=by
    have m:2^v2 r=2*2^(v2 b-1):=by rw[c];conv_lhs=>rw[<-sub_add_cancel (by omega:1<=v2 b)];rw[pow_succ']
    rw[g,m,mul_assoc,Nat.mul_div_cancel_left _ (by decide:0<2)]
   have j:ma∣2^v2 r*mr:=(by rw[<-g];exact dvd_trans ⟨2^v2 a,by rw[mul_comm,<-f]⟩ (Nat.dvd_lcm_left a b));rw[f,l];exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) ((_c (_f ha)).dvd_of_dvd_mul_left j)
 . apply ((_b k).mp rfl).2;rw[c,pow_succ']
   have h:=mul_dvd_mul_left 2 ((_a b).trans hbd);rwa[mul_div_cancel' d] at h
private lemma _j {G:Type*} [Group G] {c:G} (a:c^2=1) {m:ℕ} (hm:m % 2=1):c^m=c:=by rw[show m=2*(m/2)+1 by omega,pow_succ,pow_mul,a,one_pow,one_mul]
private lemma _k {G:Type*} [CommGroup G] [Fintype G] [DecidableEq G] (h4:G) (h7:h4≠1) (h6:h4^2=1) (h5:∀ x:G,x^2=1->x=1\/x=h4) (t:ℕ):2*(univ.filter (λ x:G=>v2 (orderOf x)=t)).card<=Fintype.card G:=by
 set A:=univ.filter (λ x:G=>v2 (orderOf x)=t);by_cases v:A=∅
 . simp[v]
 . obtain ⟨w,hw⟩:=nonempty_iff_ne_empty.mpr v;have g:∃ c:G,∀ x∈A,c*x ∉ A:=by
    have a:∀ z∈A,(orderOf z/2^t) % 2=1:=λ z hz=>by have h:=_f (orderOf_pos z).ne';rwa[(mem_filter.mp hz).2] at h
    cases t with
    | zero=>
     refine ⟨h4,λ x hx hnx=>h7 ?_⟩
     have y:orderOf x % 2=1:=(by simpa using a x hx);have h0:orderOf (h4*x) % 2=1:=(by simpa using a (h4*x) hnx);set m:=orderOf (h4*x)*orderOf x;have r:(h4*x)^m=1:=(by rw[pow_mul,pow_orderOf_eq_one,one_pow]);have h2:x^m=1:=(by dsimp[m];rw[mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]);rwa[mul_pow,h2,mul_one,_j h6 (by rw[mul_mod,h0,y])] at r
    | succ t'=>
     have f:∀ z∈A,z^(2^t'*(orderOf z/2^(t'+1)))=h4:=λ z hz=>by
      set o:=orderOf z;set j:=o/2^(t'+1);have l:o=2^(t'+1)*j:=(mul_div_cancel' ((mem_filter.mp hz).2▸_a o)).symm;have h3:(z^(2^t'*j))^2=1:=(by rw[<-pow_mul,show 2^t'*j*2=o by rw[l,pow_succ];ring];exact pow_orderOf_eq_one z);rcases h5 _ h3 with r | hneg
      . exfalso;have s:0<2^t'*j:=(by have:=orderOf_pos z;nlinarith [pow_succ 2 t']);have k:o<=2^t'*j:=le_of_dvd s (orderOf_dvd_of_pow_eq_one r);rw[l,pow_succ] at k;nlinarith
      . exact hneg
     refine ⟨w,λ x hx hwx=>?_⟩
     set b:=orderOf w/2^(t'+1);set d:=orderOf x/2^(t'+1);have n:=a w hw;have p:=a x hx;have u:(w*x)^(2^t'*(b*d))=1:=by
      rw[mul_pow,show 2^t'*(b*d)=2^t'*b*d by ring,pow_mul,f w hw,_j h6 p,
       show 2^t'*b*d=2^t'*d*b by ring,pow_mul,f x hx,_j h6 n];exact (sq h4).symm.trans h6
     have q:2^(t'+1)∣2^t'*(b*d):=((mem_filter.mp hwx).2▸_a (orderOf (w*x))).trans (orderOf_dvd_of_pow_eq_one u);rw[pow_succ] at q;have h2:=(Nat.mul_dvd_mul_iff_left (by positivity:0<2^t')).mp q
     have:(b*d) % 2=1:=(by rw[mul_mod,n,p]);omega
   obtain ⟨c,hc⟩:=g;have k:(A∪A.image (c*·)).card<=Fintype.card G:=card_le_univ _;rw[card_union_of_disjoint (disjoint_right.mpr λ _ hy=>by obtain ⟨x,hx,rfl⟩:=mem_image.mp hy;exact hc x hx),card_image_of_injective A (mul_right_injective c)] at k;omega
private lemma _l {p e:ℕ} (hp:p.Prime) (hp3:3<=p) (he:1<=e) [NeZero (p^e)] (x:(ZMod (p^e))ˣ) (m:x^2=1):x=1\/x=-1:=by
 have l:3<=p^e:=le_trans hp3 (by simpa using pow_le_pow_right hp.pos he);set a:=(x:ZMod (p^e)).val;have b:(a:ZMod (p^e))=(x:ZMod (p^e)):=ZMod.natCast_zmod_val _;have d:(x:ZMod (p^e))^2=1:=by simpa[Units.val_pow_eq_pow_val] using congrArg Units.val m
 have f:1<=a:=by
  by_contra j;rw[show (x:ZMod (p^e))=0 by rw[<-b,show a=0 by omega,Nat.cast_zero],zero_pow (by decide)] at d
  have:=le_of_dvd (by decide) ((_z0 1 (p^e)).mp (by simpa using d.symm));omega
 have c:p^e∣(a-1)*(a+1):=by have g:a^2-1=(a-1)*(a+1):=(by have:(a-1)*(a+1)+1=a^2:=(by zify [f];ring);omega);rw[<-g];exact (_z0 _ _).mp (by rw[cast_sub (by nlinarith:1<=a^2),cast_pow,cast_one,b,d,sub_self])
 have h:¬ p∣a-1\/¬ p∣a+1:=by
  by_contra hb;push Not at hb
  have k:p∣2:=(Nat.dvd_add_right hb.1).mp (by have:=hb.2;rwa[show a+1=(a-1)+2 by omega] at this)
  have:=le_of_dvd (by decide) k;omega
 rcases h with hn | hn
 . right;apply Units.ext;rw[val_neg,val_one]
   exact eq_neg_of_add_eq_zero_left (by simpa[cast_add,b] using (_z0 (a+1) (p^e)).mpr ((Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hn)).dvd_of_dvd_mul_left c))
 . left;apply Units.ext;rw[val_one]
   exact sub_eq_zero.mp (by have j:=(_z0 (a-1) (p^e)).mpr ((Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hn)).dvd_of_dvd_mul_right c);rwa[cast_sub f,cast_one,b] at j)
private lemma _m {G1 G2:Type*} [Group G1] [Group G2] [Finite G1] [Finite G2] (u1:G1) (u2:G2):
  orderOf (u1,u2)=(orderOf u1).lcm (orderOf u2):=
 dvd_antisymm
  (orderOf_dvd_iff_pow_eq_one.mpr (Prod.ext (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)) (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _))))
  (Nat.lcm_dvd (orderOf_dvd_iff_pow_eq_one.mpr (congrArg Prod.fst (pow_orderOf_eq_one (u1,u2)))) (orderOf_dvd_iff_pow_eq_one.mpr (congrArg Prod.snd (pow_orderOf_eq_one (u1,u2)))))
private lemma _n {m:ℕ} (hm:3<=m):(-1:ZMod m)≠1:=λ h=>by
 have h2:(2:ZMod m)=0:=by simpa[one_add_one_eq_two] using (show (1:ZMod m)+1=0 by calc (1:ZMod m)+1=(-1:ZMod m)+1:=by rw[h]
  _=0:=neg_add_cancel 1)
 have:=le_of_dvd (by decide) ((_z0 2 m).mp (by simpa using h2));omega
abbrev HasGoodOrder (X a:ℕ):Prop:=Nat.gcd a X=1/\∃ r∈range X,1<=r/\r % 2=0/\a^r % X=1/\(∀ k∈range r,1<=k->a^k % X≠1)/\a^(r/2) % X≠1/\a^(r/2) % X≠X-1
abbrev IsWinBase (X a:ℕ):Prop:=(1<Nat.gcd a X/\Nat.gcd a X<X)\/HasGoodOrder X a
theorem shor_splitting_density (N A B:ℕ) (hNodd:N % 2=1) (hA:1<A) (hB:1<B) (hAB_cop:Nat.gcd A B=1) (hAB_eq:A*B=N):(filter (λ a=>Nat.gcd a N=1) (range N)).card<=2*(filter (HasGoodOrder N) (range N)).card:=by
 have k3:3<=A:=by have:=_d hNodd hAB_eq;omega
 have z0:3<=B:=by have:=_d hNodd (by rw[mul_comm,hAB_eq]);omega
 have k4:9<=N:=by nlinarith
 have:NeZero N:=⟨by omega⟩
 set p:=A.minFac;have o:p.Prime:=minFac_prime (by omega);have l:p∣A:=minFac_dvd A;have y:3<=p:=by have:=o.two_le;by_contra h;rw[show p=2 by omega] at l;have:=_d hNodd hAB_eq;have:=Nat.mod_eq_zero_of_dvd l;omega
 set e:=A.factorization p;have z:1<=e:=(o.dvd_iff_one_le_factorization (by omega)).mp l;set P:=p^e;set Q:=A/P;set C:=Q*B;have h0:P*Q=A:=mul_div_cancel' (ordProj_dvd A p);have h3:3<=P:=le_trans y (by simpa using pow_le_pow_right o.pos z);have z1:1<=Q:=_pz λ h=>by rw[h,mul_zero] at h0;omega
 have z2:3<=C:=le_trans z0 (by simpa using Nat.mul_le_mul_right B z1);have z3:P*C=N:=by calc P*C=(P*Q)*B:=by ring
  _=N:=by rw[h0,hAB_eq]
 have q:Coprime P C:=(_e o (by omega)).mul_right (Coprime.coprime_dvd_left (ordProj_dvd A p) hAB_cop)
 have:NeZero P:=⟨by omega⟩;have:NeZero C:=⟨by omega⟩
 let GP:=(ZMod P)ˣ;let GC:=(ZMod C)ˣ;let GN:=(ZMod N)ˣ;let s:ZMod N ≃+* ZMod P×ZMod C:=(ZMod.ringEquivCongr z3.symm).trans (ZMod.chineseRemainder q);let b:GN ≃* GP×GC:=(Units.mapEquiv s.toMulEquiv).trans MulEquiv.prodUnits;have n:b (-1:GN)=(-1,-1):=Prod.ext (Units.ext (by change (s (-1)).1=-1;rw[map_neg,map_one];rfl)) (Units.ext (by change (s (-1)).2=-1;rw[map_neg,map_one];rfl));let g:=univ.filter (λ uv:GP×GC=>v2 (orderOf uv.1)=v2 (orderOf uv.2));let d:=univ.filter (λ uv:GP×GC=>v2 (orderOf uv.1)≠v2 (orderOf uv.2));have k1:2*g.card<=Fintype.card (GP×GC):=by
  have hs:g.card=∑ u2:GC,(univ.filter (λ u1:GP=>v2 (orderOf u1)=v2 (orderOf u2))).card:=by
   rw[card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (λ _ _=>mem_univ _)];exact sum_congr rfl λ u2 _=>card_bij (λ uv _=>uv.1)
    (λ uv h=>by simp only[mem_filter,g,mem_univ,true_and] at h ⊢;rw[<-h.2];exact h.1)
    (λ _ h₁ _ h₂ e=>Prod.ext e ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm))
    (λ u1 h=>⟨(u1,u2),by simp[g,(mem_filter.mp h).2],rfl⟩)
  rw[hs,mul_sum,Fintype.card_prod];have h5:(-1:GP)≠1:=λ h=>_n h3 (congrArg Units.val h);exact le_trans (sum_le_sum λ u2 _=>_k (-1) h5 (by simp) (_l o y z) (v2 (orderOf u2))) (by simp[mul_comm])
 have k0:Fintype.card (GP×GC)<=2*d.card:=by
  have hd:Disjoint g d:=disjoint_left.mpr λ _ h1 h2=>(mem_filter.mp h2).2 (mem_filter.mp h1).2
  have:g.card+d.card=Fintype.card (GP×GC):=(by rw[<-card_union_of_disjoint hd,show g∪d=univ by ext uv;simp[g,d,em]];rfl);omega
 have h4:∀ (m:ℕ) (hm:3<=m) (π:GN →* (ZMod m)ˣ),
   π (-1)=-1->∀ u:GN,orderOf (π u)∣orderOf u/2->u^(orderOf u/2)≠-1:=λ m hm π hπ u hd hn=>
  _n hm (by have c:=congrArg π hn;rw[map_pow,hπ,orderOf_dvd_iff_pow_eq_one.mp hd] at c;exact (by simpa using congrArg Units.val c:(1:ZMod m)=-1).symm)
 have z4:∀ u:GN,b u∈d->orderOf u % 2=0/\u^(orderOf u/2)≠1/\u^(orderOf u/2)≠-1:=λ u hu=>by
  simp only[d,mem_filter,mem_univ,true_and] at hu;let p1:GN →* GP:=(MonoidHom.fst GP GC).comp b.toMonoidHom;let p2:GN →* GC:=(MonoidHom.snd GP GC).comp b.toMonoidHom;have j:orderOf u=(orderOf (p1 u)).lcm (orderOf (p2 u)):=(by rw[<-orderOf_injective b.toMonoidHom b.injective u];exact _m (p1 u) (p2 u));rcases Nat.lt_or_gt_of_ne hu with hlt | hgt
  . obtain ⟨he,z6,h7⟩:=_h (orderOf_pos (p1 u)).ne' (orderOf_pos (p2 u)).ne' hlt
    exact ⟨j▸he,λ h1=>h7 (orderOf_dvd_of_pow_eq_one (by have c:=congrArg p2 h1;rwa[map_pow,map_one,j] at c)),
     h4 P h3 p1 (by simp[p1,n]) u (j▸z6)⟩
  . obtain ⟨he,z7,h8⟩:=_h (orderOf_pos (p2 u)).ne' (orderOf_pos (p1 u)).ne' hgt;rw[Nat.lcm_comm] at j
    exact ⟨j▸he,λ h1=>h8 (orderOf_dvd_of_pow_eq_one (by have c:=congrArg p1 h1;rwa[map_pow,map_one,j] at c)),
     h4 C z2 p2 (by simp[p2,n]) u (j▸z7)⟩
 have h6:(filter (λ a=>a.gcd N=1) (range N)).card=Fintype.card (GP×GC):=by
  rw[<-Fintype.card_congr b.toEquiv];exact card_bij (λ a h=>ZMod.unitOfCoprime a (mem_filter.mp h).2) (λ _ _=>mem_univ _)
   (λ a1 h₁ a2 h₂ e=>by simp only[mem_filter,mem_range] at h₁ h₂;have hv:=congrArg (λ u:GN=>(u:ZMod N).val) e;simp only[ZMod.coe_unitOfCoprime,ZMod.val_natCast] at hv;rwa[mod_eq_of_lt h₁.1,mod_eq_of_lt h₂.1] at hv)
   (λ u _=>⟨(u:ZMod N).val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime u⟩,Units.ext (by simp[ZMod.coe_unitOfCoprime])⟩)
 have k2:d.card<=(filter (HasGoodOrder N) (range N)).card:=by
  refine card_le_card_of_injOn (λ uv=>((b.symm uv:GN):ZMod N).val) (λ uv huv=>?_) (λ _ _ _ _ e=>b.symm.injective (Units.ext (ZMod.val_injective N e)))
  set u:=b.symm uv;set a:=(u:ZMod N).val;set r:=orderOf u;obtain ⟨z8,z9,h9⟩:=z4 u (by rw[b.apply_symm_apply];exact huv);have z5:r<N:=(by have h:=le_of_dvd (Fintype.card_pos_iff.mpr ⟨1⟩) (orderOf_dvd_card (x:=u));rw[ZMod.card_units_eq_totient] at h;have:=Nat.totient_lt N (by omega);omega);have v:∀ k,((a^k:ℕ):ZMod N)=((u^k:GN):ZMod N):=λ k=>by rw[cast_pow,ZMod.natCast_zmod_val,Units.val_pow_eq_pow_val]
  have w:∀ k,a^k % N=1↔u^k=1:=λ k=>
   ⟨λ hk=>Units.ext (by rw[val_one,<-v k,<-ZMod.natCast_mod,hk,cast_one]),
    λ hk=>by have h2:=(ZMod.natCast_eq_natCast_iff' (a^k) 1 N).mp (by rw[v k,hk,val_one,cast_one]);rwa[mod_eq_of_lt (by omega:1<N)] at h2⟩
  simp only[mem_coe,mem_filter,mem_range,HasGoodOrder]
  refine ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime u,r,z5,orderOf_pos u,z8,(w r).mpr (pow_orderOf_eq_one u),
   λ k hk hk1 hm=>by have:=le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one ((w k).mp hm));omega,
   λ hm=>z9 ((w (r/2)).mp hm),
   λ hm=>h9 (Units.ext (by rw[val_neg,val_one,<-v (r/2),<-ZMod.natCast_mod,hm];refine eq_neg_of_add_eq_zero_left ?_;have:(N-1:ℕ)+1=N:=sub_add_cancel (by omega);norm_cast;rw[this,ZMod.natCast_self]))⟩
 rw[h6];omega
theorem prime_power_or_even_or_split (N:ℕ) (hN:2<=N) (hcomp:¬ N.Prime):(2∣N/\2<N)\/(∃ p e,p.Prime/\2<=e/\p<N/\p^e=N)\/(N % 2=1/\15<=N/\∃ A B,1<A/\1<B/\Nat.gcd A B=1/\A*B=N):=by
 by_cases j:N % 2=0
 . exact Or.inl ⟨dvd_of_mod_eq_zero j,by by_contra h;exact hcomp (by rw[show N=2 by omega];exact Nat.prime_two)⟩
 . right;have f:N % 2=1:=(by omega);set p:=N.minFac;have b:p.Prime:=minFac_prime (by omega);have g:p∣N:=minFac_dvd N
   have k:3<=p:=(by have:=b.two_le;by_contra h;rw[show p=2 by omega] at g;have:=Nat.mod_eq_zero_of_dvd g;omega);set e:=N.factorization p;have l:1<=e:=(b.dvd_iff_one_le_factorization (by omega)).mp g;set A:=p^e;set B:=N/A;have a:A*B=N:=mul_div_cancel' (ordProj_dvd N p);have q:3<=A:=le_trans k (by simpa using pow_le_pow_right b.pos l);by_cases m:B=1
   . left;have d:p^e=N:=(by rw[<-a,m,mul_one]);have n:2<=e:=(by by_contra h;rw[show e=1 by omega,pow_one] at d;rw[<-d] at hcomp;exact hcomp b);exact ⟨p,e,b,n,by rw[<-d];exact lt_of_eq_of_lt (pow_one p).symm (Nat.pow_lt_pow_right b.one_lt (by omega)),d⟩
   . right
     have r:1<=B:=_pz λ h=>by rw[h,mul_zero] at a;omega
     have c:Coprime A B:=_e b (by omega);have s:=_d f a;have t:=_d f (by rw[mul_comm,a]);have u:A≠B:=λ h=>by rw[h] at c;have:B=1:=(by simpa using c.gcd_eq_one);omega
     have o:15<=N:=(by rw[<-a];have v:3<=B:=(by omega);have:5<=A\/5<=B:=(by omega);rcases this with _ | _<;>nlinarith);exact ⟨f,o,A,B,by omega,by omega,c.gcd_eq_one,a⟩
theorem pow_exp_lt_of_lt_two_pow {b e n:ℕ} (hb:2<=b) (hlt:b^e<2^n):e<n:=
 (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (lt_of_le_of_lt (Nat.pow_le_pow_left hb e) hlt)
theorem win_base_card_ge (X A B:ℕ) (hXodd:X % 2=1) (hA:1<A) (hB:1<B) (hAB_cop:Nat.gcd A B=1) (hAB_eq:A*B=X):X<=3*(filter (IsWinBase X) (range X)).card:=by
 have g:3<=X:=by nlinarith
 let sC:=filter (λ a=>a.gcd X=1) (range X);let sD:=filter (λ a=>1<a.gcd X/\a.gcd X<X) (range X);let sG:=filter (HasGoodOrder X) (range X);let sW:=filter (IsWinBase X) (range X);have b:Disjoint sC sD:=disjoint_left.mpr λ _ h1 h2=>by simp only[sC,sD,mem_filter] at h1 h2;omega
 have c:sC∪sD=(range X).erase 0:=by
  ext a;simp only[sC,sD,mem_union,mem_filter,mem_erase,mem_range]
  refine ⟨λ h=>?_,λ ⟨hn0,hlt⟩=>?_⟩
  . rcases h with ⟨hlt,d⟩ | ⟨hlt,_,h2⟩
    . exact ⟨λ h0=>by rw[h0,Nat.gcd_zero_left] at d;omega,hlt⟩
    . exact ⟨λ h0=>by rw[h0,Nat.gcd_zero_left] at h2;omega,hlt⟩
  . have:=Nat.gcd_pos_of_pos_left X (by omega:0<a);have:=Nat.gcd_le_left X (by omega:0<a)
    by_cases d:a.gcd X=1
    . exact Or.inl ⟨hlt,d⟩
    . exact Or.inr ⟨hlt,by omega,by omega⟩
 have j:sC.card+sD.card=X-1:=by rw[<-card_union_of_disjoint b,c,card_erase_of_mem (mem_range.mpr (by omega)),card_range]
 have f:Disjoint sD sG:=disjoint_left.mpr λ _ h1 h2=>by simp only[sD,sG,mem_filter] at h1 h2;omega
 have k:sD.card+sG.card<=sW.card:=by rw[<-card_union_of_disjoint f];exact card_le_card λ a ha=>by simp only[sD,sG,sW,mem_union,mem_filter] at ha ⊢;rcases ha with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>[exact ⟨h1,Or.inl h2⟩;exact ⟨h1,Or.inr h2⟩]
 have l:sC.card<=2*sG.card:=shor_splitting_density X A B hXodd hA hB hAB_cop hAB_eq;change X<=3*sW.card;omega
theorem mod_uniform_win_base (n X A B:ℕ) (hXlt:X<2^n) (hXodd:X % 2=1) (hA:1<A) (hB:1<B) (hAB_cop:Nat.gcd A B=1) (hAB_eq:A*B=X):2^(n+1)<=6*(filter (λ a=>IsWinBase X (a % X)) (range (2^(n+1)))).card:=by
 have b:0<X:=by nlinarith
 set q:=2^(n+1)/X;have f:2^(n+1)=2*2^n:=by ring
 have g:1<=q:=div_pos (by omega) b;have h:2^(n+1)<(q+1)*X:=by have m:X*q+2^(n+1) % X=2^(n+1):=div_add_mod _ _;have:=mod_lt (2^(n+1)) b;nlinarith
 let sW:=filter (IsWinBase X) (range X);let sR:=filter (λ a=>IsWinBase X (a % X)) (range (2^(n+1)));have j:q*sW.card<=sR.card:=by
  rw[<-show (range q×ˢsW).card=q*sW.card by rw[card_product,card_range]];refine card_le_card_of_injOn (λ kr=>kr.1*X+kr.2) ?_ ?_
  . rintro ⟨k,r⟩ hkr;simp only[mem_coe,mem_product,mem_range,sW,sR,mem_filter] at hkr ⊢
    exact ⟨by have l:q*X<=2^(n+1):=Nat.div_mul_le_self _ _;nlinarith [hkr.1,hkr.2.1],
     by rw[Nat.mul_add_mod_self_right,mod_eq_of_lt hkr.2.1];exact hkr.2.2⟩
  . rintro ⟨k1,r1⟩ h1 ⟨k2,r2⟩ h2 heq
    simp only[mem_coe,mem_product,mem_range,sW,mem_filter] at h1 h2;change k1*X+r1=k2*X+r2 at heq;have c:r1=r2:=(by have d:=congrArg (· % X) heq;rwa[Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,mod_eq_of_lt h1.2.1,mod_eq_of_lt h2.2.1] at d);subst c;exact Prod.ext (Nat.eq_of_mul_eq_mul_right b (by dsimp only;omega)) rfl
 have o:=win_base_card_ge X A B hXodd hA hB hAB_cop hAB_eq;nlinarith
theorem mod_uniform_win_base_real (n X A B:ℕ) (hXlt:X<2^n) (hXodd:X % 2=1) (hA:1<A) (hB:1<B) (hAB_cop:Nat.gcd A B=1) (hAB_eq:A*B=X):(1:ℝ)/6<=((filter (λ a=>IsWinBase X (a % X)) (range (2^(n+1)))).card:ℝ)/(2^(n+1):ℝ):=by
 have b:(2^(n+1):ℝ)<=6*((filter (λ a=>IsWinBase X (a % X)) (range (2^(n+1)))).card:ℝ):=by exact_mod_cast mod_uniform_win_base n X A B hXlt hXodd hA hB hAB_cop hAB_eq
 rw[div_le_div_iff₀ (by norm_num:(0:ℝ)<6) (by positivity)];linarith
theorem gcd_sub_one_nontrivial {X a r:ℕ} (hX:3<=X) (hcop:Nat.gcd a X=1) (_hr:1<=r) (heven:r % 2=0) (hpow:a^r % X=1) (hne1:a^(r/2) % X≠1) (hneneg1:a^(r/2) % X≠X-1):1<a^(r/2) % X/\let g:=Nat.gcd (a^(r/2) % X-1) X;1<g/\g<X/\g∣X:=by
 set z:=a^(r/2) % X;have h:z<X:=mod_lt _ (by omega);have j:z≠0:=λ h0=>by
  have c:X∣1:=by have:=Nat.dvd_gcd (dvd_of_mod_eq_zero h0) (dvd_refl X);rwa[(Coprime.pow_left (r/2) hcop).gcd_eq_one] at this
  have:=le_of_dvd (by decide) c;omega
 set g:=(z-1).gcd X;refine ⟨by omega,?_,lt_of_le_of_lt (Nat.gcd_le_left X (by omega)) (by omega),_gR _ _⟩
 by_contra hle;have d:g=1:=by have:=gcd_pos_of_pos_right (z-1) (by omega:0<X);omega
 have k:z^2 % X=1:=by
  calc z^2 % X=(a^(r/2)*a^(r/2)) % X:=by rw[sq];exact (mul_mod _ _ X).symm
   _=a^r % X:=by rw[<-pow_add,show r/2+r/2=r by omega]
   _=1:=hpow
 have f:X∣(z-1)*(z+1):=by have b:(z-1)*(z+1)=z^2-1:=(by have:(z-1)*(z+1)+1=z^2:=(by zify [show 1<=z by omega];ring);omega);rw[b];exact dvd_of_mod_eq_zero (by have:=div_add_mod (z^2) X;rw[show z^2-1=X*(z^2/X) by omega,Nat.mul_mod_right])
 have:=le_of_dvd (by omega) ((Nat.coprime_comm.mpr d).dvd_of_dvd_mul_left f);omega
theorem totient_lower_bound (r:ℕ) (hr:1<=r):(r:ℝ)<=(totient r:ℝ)*((Nat.log 2 r:ℝ)+1):=by
 set s:=r.primeFactors;set t:=s.card;let e:Fin t ↪o ℕ:=s.orderEmbOfFin rfl;have a:∀ i:Fin t,e i∈s:=λ i=>by have:e i∈Set.range e:=Set.mem_range_self i;rwa[range_orderEmbOfFin] at this
 have n:∀ i:Fin t,i.val+2<=e i:=by
  rintro ⟨k,hk⟩;induction k with
  | zero=>exact (Nat.prime_of_mem_primeFactors (a ⟨0,hk⟩)).two_le
  | succ k ih=>have:=e.strictMono (show (⟨k,by omega⟩:Fin t)<⟨k+1,hk⟩ from by show k<k+1;omega);have:=ih (by omega);dsimp only at this ⊢;omega
 have q:t<=Nat.log 2 r:=Nat.le_log_of_pow_le (by decide) (by
  calc 2^t=∏ _p∈s,2:=by simp[t]
   _<=∏ p∈s,p:=prod_le_prod λ p hp=>(Nat.prime_of_mem_primeFactors hp).two_le
   _<=r:=le_of_dvd (by omega) (Nat.prod_primeFactors_dvd r))
 have b:(totient r:ℝ)=r*∏ p∈s,(1-(p:ℝ)⁻¹):=by simpa[s,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_inv] using congrArg (Rat.cast (K:=ℝ)) (Nat.totient_eq_mul_prod_factors r)
 have c:∏ p∈s,(1-(p:ℝ)⁻¹)=∏ i:Fin t,(1-(e i:ℝ)⁻¹):=
  (prod_bij (λ i _=>e i) (λ i _=>a i) (λ _ _ _ _ h=>e.injective h)
   (λ p hp=>by obtain ⟨i,rfl⟩:=(by rw[range_orderEmbOfFin];exact hp:p∈Set.range e);exact ⟨i,mem_univ _,rfl⟩) (λ _ _=>rfl)).symm
 have d:∀ m,∏ i:Fin m,((i.val+1:ℝ)/(i.val+2:ℝ))=1/((m:ℝ)+1):=λ m=>by
  induction m with
  | zero=>simp
  | succ m ih=>rw[Fin.prod_univ_castSucc];simp only[Fin.val_castSucc,Fin.val_last,cast_add,cast_one,ih];field_simp;ring
 have u:∀ m (f g:Fin m->ℝ),(∀ i,0<=f i)->(∀ i,f i<=g i)->∏ i,f i<=∏ i,g i:=λ m=>by
  induction m with | zero=>intros;simp | succ m ih=>intro f g hf hfg;rw[Fin.prod_univ_castSucc,Fin.prod_univ_castSucc];exact mul_le_mul (ih _ _ (λ _=>hf _) (λ _=>hfg _)) (hfg _) (hf _) (prod_nonneg λ _ _=>le_trans (hf _) (hfg _))
 have j:1/((t:ℝ)+1)<=∏ p∈s,(1-(p:ℝ)⁻¹):=by rw[c,<-d t];refine u t _ _ (λ _=>by positivity) λ i=>?_;have v:(i.val:ℝ)+2<=e i:=(by exact_mod_cast n i);have w:=(inv_le_inv₀ (lt_of_lt_of_le (by positivity) v) (by positivity:(0:ℝ)<(i.val:ℝ)+2)).mpr v;rw[show ((i.val:ℝ)+1)/((i.val:ℝ)+2)=1-((i.val:ℝ)+2)⁻¹ by field_simp;ring];linarith
 have l:1/((Nat.log 2 r:ℝ)+1)<=∏ p∈s,(1-(p:ℝ)⁻¹):=
  le_trans (one_div_le_one_div_of_le (by positivity) (by linarith [show (t:ℝ)<=Nat.log 2 r by exact_mod_cast q])) j
 rw[b,mul_assoc];exact le_mul_of_one_le_right (by positivity) (by rw[<-div_le_iff₀ (by positivity:(0:ℝ)<(Nat.log 2 r:ℝ)+1)];exact l)
theorem totient_lower_bound_lt_pow (r n:ℕ) (hr:1<=r) (hlt:r<2^n):(r:ℝ)<=(totient r:ℝ)*((n:ℝ)+1):=
 le_trans (totient_lower_bound r hr) (mul_le_mul_of_nonneg_left (by
  have hlog:Nat.log 2 r<=n:=le_trans (Nat.log_mono_right (le_of_lt hlt)) (by rw[Nat.log_pow (by decide)])
  linarith [show (Nat.log 2 r:ℝ)<=n by exact_mod_cast hlog]) (by positivity))
theorem card_coprime_range_eq_totient (r:ℕ):(filter (λ s=>Nat.gcd s r=1) (range r)).card=totient r:=by rw[totient];congr 1;ext s;simp[Coprime,Nat.gcd_comm]
def cf (l:List ℕ):ℕ×ℕ:=List.foldr (λ (a:ℕ) (pq:ℕ×ℕ)=>(a*pq.1+pq.2,pq.1)) (1,0) l
def cfMat:List ℕ->(ℕ×ℕ)×(ℕ×ℕ)
 | []=>((1,0),(0,1))
 | a :: l=>let m:=cfMat l;((a*m.1.1+m.2.1,a*m.1.2+m.2.2),(m.1.1,m.1.2))
lemma cfMat_fst_col (l:List ℕ):((cfMat l).1.1,(cfMat l).2.1)=cf l:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
  have b:(cfMat l).1.1=(cf l).1:=(by have h:=congrArg Prod.fst ih;exact h);have c:(cfMat l).2.1=(cf l).2:=(by have h:=congrArg Prod.snd ih;exact h);change (a*(cfMat l).1.1+(cfMat l).2.1,(cfMat l).1.1)=(a*(cf l).1+(cf l).2,(cf l).1);rw[b,c]
private lemma _o (l:List ℕ):(cfMat l).2.1=(cf l).2:=congrArg Prod.snd (cfMat_fst_col l)
lemma cf_append (l1 l2:List ℕ):cf (l1++l2)=((cfMat l1).1.1*(cf l2).1+(cfMat l1).1.2*(cf l2).2,(cfMat l1).2.1*(cf l2).1+(cfMat l1).2.2*(cf l2).2):=by
 induction l1 with
 | nil=>simp[cfMat]
 | cons a l1 ih=>rw[cons_append];change (a*(cf (l1++l2)).1+(cf (l1++l2)).2,(cf (l1++l2)).1)=_;rw[ih];dsimp only[cfMat];apply Prod.ext<;>ring
private lemma _q (l:List ℕ) (a:ℕ):cfMat (l++[a])=((a*(cfMat l).1.1+(cfMat l).1.2,(cfMat l).1.1),(a*(cfMat l).2.1+(cfMat l).2.2,(cfMat l).2.1)):=by
 induction l with
 | nil=>simp[cfMat]
 | cons b l ih=>rw[cons_append];dsimp only[cfMat];rw[ih];apply Prod.ext<;>apply Prod.ext<;>ring
private lemma _r (l:List ℕ):((cfMat l).1.1:ℤ)*(cfMat l).2.2-((cfMat l).1.2:ℤ)*(cfMat l).2.1=(-1:ℤ)^l.length:=by
 induction l with
 | nil=>simp[cfMat]
 | cons a l ih=>simp only[cfMat,length_cons,pow_succ];push_cast;linarith
private lemma _s (l:List ℕ) (hne:l≠[]) (hp:∀ a∈l,1<=a):(cfMat l).1.2<=(cfMat l).1.1/\(cfMat l).2.2<=(cfMat l).2.1:=by
 induction l with
 | nil=>exact absurd rfl hne
 | cons a t ih=>
  have c:=hp a (by simp);cases t with
  | nil=>simp[cfMat];omega
  | cons b t'=>
   obtain ⟨h1,h2⟩:=ih (by simp) (λ x hx=>hp x (mem_cons_of_mem a hx));exact ⟨by change a*(cfMat (b :: t')).1.2+(cfMat (b :: t')).2.2<=a*(cfMat (b :: t')).1.1+(cfMat (b :: t')).2.1;have:=Nat.mul_le_mul_left a h1;omega,h1⟩
private lemma _t (l:List ℕ) (hne:l≠[]) (ht:∀ a∈l.tail,1<=a):(cfMat l).2.2<=(cfMat l).2.1:=by
 cases l with | nil=>exact absurd rfl hne | cons a t=>cases t with | nil=>simp[cfMat] | cons b t'=>exact (_s (b :: t') (by simp) ht).1
def euclidCF (a b:ℕ):List ℕ:=
 match b with
 | 0=>[]
 | b'+1=>if a % (b'+1)=0 then [a/(b'+1)] else (a/(b'+1)) :: euclidCF (b'+1) (a % (b'+1))
termination_by b
decreasing_by exact mod_lt a (succ_pos b')
private lemma _u (b:ℕ):∀ a,1<=b->a.gcd b=1->euclidCF a b≠[]/\(∀ x∈(euclidCF a b).tail,1<=x)/\cf (euclidCF a b)=(a,b)/\(b<=a->∀ x∈euclidCF a b,1<=x)/\(2<=b->∃ l c,l≠[]/\euclidCF a b=l++[c]/\2<=c):=by
 induction b using Nat.strong_induction_on with
 | ind b ih=>
  intro a hb hc;obtain ⟨b',rfl⟩:∃ b',b=b'+1:=⟨b-1,by omega⟩;rw[euclidCF];by_cases g:a % (b'+1)=0
  . simp only[g,↓reduceIte];have:b'=0:=(by have:=Nat.gcd_eq_right (dvd_of_mod_eq_zero g);omega);subst this;exact ⟨by simp,by simp,by simp[cf],λ hle x hx=>by simp at hx;subst hx;simpa using hle,λ _=>by omega⟩
  . simp only[g,↓reduceIte];have d:a % (b'+1)<b'+1:=mod_lt a (succ_pos b');obtain ⟨_,_,hcf',hp',hl'⟩:=ih (a % (b'+1)) d (b'+1) (by omega) (by rwa[Nat.gcd_comm,Nat.gcd_rec,Nat.gcd_comm] at hc);have f:=hp' (le_of_lt d);refine ⟨by simp,f,?_,λ hle x hx=>?_,λ hb2=>?_⟩
    . change ((a/(b'+1))*(cf _).1+(cf _).2,(cf _).1)=(a,b'+1);rw[hcf'];exact Prod.ext (by dsimp only;rw[mul_comm];exact div_add_mod a (b'+1)) rfl
    . rcases List.mem_cons.mp hx with rfl | hx'
      . exact div_pos hle (succ_pos b')
      . exact f x hx'
    . by_cases h:a % (b'+1)=1
      . exact ⟨[a/(b'+1)],b'+1,by simp,by rw[h,euclidCF];simp[show (b'+1) % 1=0 by omega],hb2⟩
      . obtain ⟨pre',c,_,j,k⟩:=hl' (by omega);exact ⟨(a/(b'+1)) :: pre',c,by simp,by rw[j];rfl,k⟩
private lemma _v (s r:ℕ) (hr:1<=r) (hc:s.gcd r=1) (p:Bool) (hv:p=true\/s≠0\/2<=r):∃ l:List ℕ,l≠[]/\(∀ x∈l.tail,1<=x)/\cf l=(s,r)/\(l.length % 2=1↔p=true):=by
 by_cases d:r=1
 . subst d;cases p with
   | true=>exact ⟨[s],by simp,by simp,by simp[cf],by simp⟩
   | false=>exact ⟨[s-1,1],by simp,by simp,by simp[cf];rcases hv with h | h | h<;>first | exact absurd h (by decide) | omega,by simp⟩
 . obtain ⟨n,ht,f,_,hl⟩:=_u r s hr hc;set l0:=euclidCF s r;by_cases j:(l0.length % 2=1↔p=true)
   . exact ⟨l0,n,ht,f,j⟩
   . obtain ⟨pre,c,g,b,o⟩:=hl (Nat.lt_of_le_of_ne hr (Ne.symm d));set l1:=pre++[c-1,1];refine ⟨l1,by simp[l1],?_,?_,?_⟩
     . cases pre with
       | nil=>exact absurd rfl g
       | cons a pt=>
        have k:∀ x∈pt++[c],1<=x:=(by have:l0.tail=pt++[c]:=(by rw[b];rfl);rwa[<-this]);intro x hx;simp only[l1,cons_append,List.tail_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with hpt | rfl | rfl
        . exact k x (List.mem_append_left [c] hpt)
        . omega
        . omega
     . have m:cf [c-1,1]=cf [c]:=(by simp[cf];omega);rw[show l1=pre++[c-1,1] from rfl,cf_append,m,<-cf_append,<-b];exact f
     . have:l1.length=l0.length+1:=(by rw[b];simp[l1]);rw[this];cases p<;>simp at j ⊢<;>omega
private lemma _w (l:List ℕ) (hne:l≠[]) (hp:∀ w∈l,1<=w):1<=(cf l).1:=by
 induction l with
 | nil=>exact absurd rfl hne
 | cons u t ih=>
  have a:=hp u (by simp);cases t with
  | nil=>simpa[cf] using a
  | cons v t'=>have:=ih (by simp) (λ w hw=>hp w (mem_cons_of_mem u hw));change 1<=u*(cf (v :: t')).1+(cf (v :: t')).2;nlinarith
lemma cf_unique_euclid (l:List ℕ) (a b:ℕ) (hne:l≠[]) (ht:∀ x∈l.tail,1<=x) (hl:2<=l.length->2<=l.getLast hne) (hcf:cf l=(a,b)):l=euclidCF a b:=by
 induction l generalizing a b with
 | nil=>exact absurd rfl hne
 | cons x t ih=>
  cases t with
  | nil=>
   simp only[cf,List.foldr_cons,List.foldr_nil] at hcf;have f:x=a:=(by simpa using congrArg Prod.fst hcf);have c:1=b:=(by simpa using congrArg Prod.snd hcf);subst f;subst c;rw[euclidCF];simp[show x % 1=0 by omega]
  | cons y t'=>
   set p:=(cf (y :: t')).1;set q:=(cf (y :: t')).2;have f:x*p+q=a:=(by simpa[cf,p,q] using congrArg Prod.fst hcf);have c:p=b:=(by simpa[cf,p] using congrArg Prod.snd hcf);have j:∀ z∈(y :: t').tail,1<=z:=λ z m=>ht z (mem_cons_of_mem y m);have k:2<=(y :: t').length->2<=(y :: t').getLast (by simp):=λ _=>by simpa[List.getLast_cons (by simp:y :: t'≠[])] using hl (by simp)
   have n:1<=q:=(by cases t' with | nil=>simp[q,cf] | cons z t''=>simpa[q,cf] using _w (z :: t'') (by simp) (λ w hw=>ht w (mem_cons_of_mem y hw)));have d:q<p:=by
    cases t' with
    | nil=>have:2<=y:=(by simpa using hl (by simp));simp[p,q,cf];omega
    | cons z t''=>
     have o:1<=y:=ht y (by simp);have m:1<=(cf (z :: t'')).2:=(by cases t'' with | nil=>simp[cf] | cons u t'''=>simpa[cf] using _w (u :: t''') (by simp) (λ w hw=>ht w (mem_cons_of_mem y (mem_cons_of_mem z hw))));change (cf (z :: t'')).1<y*(cf (z :: t'')).1+(cf (z :: t'')).2;nlinarith
   obtain ⟨b',hb'⟩:∃ b',b=b'+1:=⟨b-1,by omega⟩;have g:a % (b'+1)=q:=(by rw[<-hb',<-f,<-c,mul_comm,Nat.mul_add_mod_self_left,mod_eq_of_lt d]);have h:a/(b'+1)=x:=(by rw[<-hb',<-f,<-c,mul_comm,Nat.mul_add_div (by omega:0<p),Nat.div_eq_of_lt d,add_zero]);rw[hb',euclidCF,g,h];simp only[show q≠0 by omega,↓reduceIte];rw[<-hb',<-c];exact congrArg (x :: ·) (ih p q (by simp) j k rfl)
lemma euclidCF_scale (d a b:ℕ) (hd:1<=d):euclidCF (d*a) (d*b)=euclidCF a b:=by
 induction b using Nat.strong_induction_on generalizing a with
 | ind b ih=>
  cases b with
  | zero=>simp[euclidCF]
  | succ b'=>
   obtain ⟨m,hm⟩:∃ m,d*(b'+1)=m+1:=⟨d*(b'+1)-1,(sub_add_cancel (by nlinarith)).symm⟩;rw[euclidCF,hm,euclidCF,<-hm,Nat.mul_mod_mul_left,Nat.mul_div_mul_left _ _ (by omega:0<d)];by_cases h:a % (b'+1)=0
   . simp[h]
   . simp only[Nat.mul_ne_zero (by omega:d≠0) h,h,↓reduceIte];exact congrArg ((a/(b'+1)) :: ·) (ih (a % (b'+1)) (mod_lt a (succ_pos b')) (b'+1))
private lemma _x (y Q:ℕ) (hQ:1<=Q):(y/y.gcd Q).gcd (Q/y.gcd Q)=1:=by
 set d:=y.gcd Q;have a:0<d:=gcd_pos_of_pos_right y (by omega)
 exact Nat.dvd_one.mp ((Nat.mul_dvd_mul_iff_left a).mp (by
  rw[mul_one];exact Nat.dvd_gcd
   (by conv_rhs=>rw[<-mul_div_cancel' (_gL y Q)]
       exact mul_dvd_mul_left d (_gL _ _))
   (by conv_rhs=>rw[<-mul_div_cancel' (_gR y Q)]
       exact mul_dvd_mul_left d (_gR _ _))))
private lemma _y (y Q:ℕ) (hQ:1<=Q):euclidCF y Q=euclidCF (y/y.gcd Q) (Q/y.gcd Q):=by have h:=euclidCF_scale (y.gcd Q) (y/y.gcd Q) (Q/y.gcd Q) (gcd_pos_of_pos_right y (by omega));rwa[mul_div_cancel' (_gL y Q),mul_div_cancel' (_gR y Q)] at h
theorem legendre_cf_recovery_euclid (y Q s r:ℕ) (hQ:1<=Q) (hr:1<=r) (hcop:Nat.gcd s r=1) (happrox:|(y:ℝ)/(Q:ℝ)-(s:ℝ)/(r:ℝ)|<1/(2*(r:ℝ)^2)):∃ k,1<=k/\k<=(euclidCF y Q).length/\cf (List.take k (euclidCF y Q))=(s,r):=by
 set d:=y.gcd Q;have z5:0<d:=gcd_pos_of_pos_right y (by omega);set y0:=y/d;set Q0:=Q/d;have z6:=mul_div_cancel' (_gL y Q);have z7:=mul_div_cancel' (_gR y Q);have k7:1<=Q0:=div_pos (le_of_dvd (by omega) (_gR y Q)) z5;have h3:=_x y Q hQ;rw[_y y Q hQ];change ∃ k,1<=k/\k<=(euclidCF y0 Q0).length/\cf (List.take k (euclidCF y0 Q0))=(s,r);have z8:(0:ℝ)<Q:=by positivity
 have m:(0:ℝ)<Q0:=by positivity
 have w:(0:ℝ)<r:=by positivity
 rw[show (y:ℝ)/Q=(y0:ℝ)/Q0 by rw[div_eq_div_iff z8.ne' m.ne'];have h1:(y:ℝ)=d*y0:=(by exact_mod_cast z6.symm);have h2:(Q:ℝ)=d*Q0:=(by exact_mod_cast z7.symm);rw[h1,h2];ring] at happrox;by_cases f:y0*r=s*Q0
 . have z1:y0=s:=dvd_antisymm ((show Coprime y0 Q0 from h3).dvd_of_dvd_mul_right ⟨r,f.symm⟩) ((show Coprime s r from hcop).dvd_of_dvd_mul_right ⟨Q0,f⟩);have hQ0r':Q0=r:=dvd_antisymm ((Coprime.symm h3).dvd_of_dvd_mul_left ⟨s,by rw[f,mul_comm]⟩) ((Coprime.symm hcop).dvd_of_dvd_mul_left ⟨y0,by rw[<-f,mul_comm]⟩);obtain ⟨n,_,o,_,_⟩:=_u r s hr hcop;rw[z1,hQ0r'];exact ⟨(euclidCF s r).length,_pz (List.length_pos_iff.mpr n).ne',le_rfl,by rw[List.take_length];exact o⟩
 . have z:∀ (odd:Bool) (v:ℕ),1<=v->(v:ℝ)=|(y0:ℝ)*r-(s:ℝ)*Q0|->(odd=true\/s≠0\/2<=r)->
     (v:ℤ)=(if odd then (1:ℤ) else -1)*((y0:ℤ)*r-(s:ℤ)*Q0)->
     ∃ k,1<=k/\k<=(euclidCF y0 Q0).length/\cf (List.take k (euclidCF y0 Q0))=(s,r):=λ odd v hvp hvr hval k0=>by
    have z2:2*v*r<Q0:=by
     rw[show |(y0:ℝ)/Q0-(s:ℝ)/r|=(v:ℝ)/((Q0:ℝ)*r) by rw[show (y0:ℝ)/Q0-(s:ℝ)/r=((y0:ℝ)*r-(s:ℝ)*Q0)/((Q0:ℝ)*r) by field_simp[m.ne',w.ne'],abs_div,<-hvr,abs_of_pos (mul_pos m w)]] at happrox;have h0:=(div_lt_div_iff₀ (mul_pos m w) (by positivity:(0:ℝ)<2*(r:ℝ)^2)).mp happrox
     exact_mod_cast lt_of_mul_lt_mul_right (by linarith:(2*(v:ℝ)*r)*r<Q0*r) w.le
    obtain ⟨pref,n,ht,o,h7⟩:=_v s r hr hcop odd hval;set p:=(cfMat pref).1.1;set p':=(cfMat pref).1.2;set q:=(cfMat pref).2.1;set q':=(cfMat pref).2.2;have z9:p=s:=(by have h:=cfMat_fst_col pref;rw[o] at h;exact congrArg Prod.fst h);have h4:q=r:=(by dsimp[q];rw[_o,o]);set b:ℤ:=if odd then -1 else 1
    have h5:b*b=1:=(by cases odd<;>simp[b]);have h6:(p:ℤ)*q'-(p':ℤ)*q=b:=by
     have hd:=_r pref;rw[show pref.length=2*(pref.length/2)+pref.length % 2 by omega,pow_add,pow_mul] at hd;norm_num at hd;cases odd<;>simp only[b,↓reduceIte,Bool.false_eq_true]
     . rw[show pref.length % 2=0 by have:¬ pref.length % 2=1:=(by simpa using h7);omega] at hd;simpa using hd
     . rw[h7.mpr rfl] at hd;simpa using hd
    set j:ℤ:=b*((q':ℤ)*y0-(p':ℤ)*Q0);have hvz':(v:ℤ)=(-b)*((y0:ℤ)*q-(p:ℤ)*Q0):=(by rw[z9,h4,k0];cases odd<;>simp[b]);have hy:(p:ℤ)*j+(p':ℤ)*v=y0:=(by rw[hvz',show (p:ℤ)*j+(p':ℤ)*(-b*((y0:ℤ)*q-(p:ℤ)*Q0))=b*((p:ℤ)*q'-(p':ℤ)*q)*y0 by dsimp[j];ring,h6,h5,one_mul]);have hQ':(q:ℤ)*j+(q':ℤ)*v=Q0:=(by rw[hvz',show (q:ℤ)*j+(q':ℤ)*(-b*((y0:ℤ)*q-(p:ℤ)*Q0))=b*((p:ℤ)*q'-(p':ℤ)*q)*Q0 by dsimp[j];ring,h6,h5,one_mul]);have k8:(v:ℤ)<j:=(by have h1:(2:ℤ)*v*q<Q0:=(by rw[h4];exact_mod_cast z2);have h2:(q':ℤ)*v<=(q:ℤ)*v:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (_t pref n ht)) (Int.natCast_nonneg v);exact lt_of_mul_lt_mul_left (by linarith:(q:ℤ)*v<(q:ℤ)*j) (by rw[h4];omega:(0:ℤ)<=q));set u:=j.toNat;have h8:(u:ℤ)=j:=Int.toNat_of_nonneg (by omega);have h9:p*u+p'*v=y0:=(by exact_mod_cast (by push_cast;rw[h8];exact hy:((p*u+p'*v:ℕ):ℤ)=y0));have z0:q*u+q'*v=Q0:=by exact_mod_cast (by push_cast;rw[h8];exact hQ':((q*u+q'*v:ℕ):ℤ)=Q0)
    have z3:u.gcd v=1:=Nat.dvd_one.mp (h3▸Nat.dvd_gcd
     (by change u.gcd v∣y0;rw[<-h9];exact dvd_add (dvd_mul_of_dvd_right (_gL _ _) _) (dvd_mul_of_dvd_right (_gR _ _) _))
     (by change u.gcd v∣Q0;rw[<-z0];exact dvd_add (dvd_mul_of_dvd_right (_gL _ _) _) (dvd_mul_of_dvd_right (_gR _ _) _)))
    obtain ⟨t,_,z4,k4,k5⟩:=_u v u hvp z3;set g:=euclidCF u v;have k1:2<=g.getLast t:=by
     by_cases k2:v=1
     . have:g=[u]:=(by simp only[g,k2];rw[euclidCF];simp[show u % 1=0 by omega]);simp[this];omega
     . obtain ⟨_,c,_,f,k6⟩:=k5 (by omega);simp[f,k6]
    have k3:pref++g=euclidCF y0 Q0:=cf_unique_euclid (pref++g) y0 Q0 (by simp[t])
     (by cases hpf:pref with
      | nil=>exact absurd hpf n
      | cons a pt=>
        intro x hx;rcases List.mem_append.mp hx with hm | hm
        . exact ht x (by rw[hpf];exact hm)
        . exact k4 (by omega) x hm)
     (λ _=>by rw[List.getLast_append_of_ne_nil (l:=pref) (h₂:=t)];exact k1)
     (by rw[cf_append,z4];exact Prod.ext h9 z0)
    rw[<-k3];exact ⟨pref.length,_pz (List.length_pos_iff.mpr n).ne',by simp,by rw[List.take_left];exact o⟩
   rcases lt_or_gt_of_ne f with h0 | hgt
   . have hs:(s*Q0-y0*r)+y0*r=s*Q0:=sub_add_cancel (le_of_lt h0);exact z false (s*Q0-y0*r) (by omega)
      (by rw[abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le_of_lt h0))];linarith [show ((s*Q0-y0*r:ℕ):ℝ)+(y0:ℝ)*r=(s:ℝ)*Q0 by exact_mod_cast hs])
      (Or.inr (Or.inl λ hs0=>by rw[hs0,zero_mul] at h0;omega)) (by simp;omega)
   . have hs:(y0*r-s*Q0)+s*Q0=y0*r:=sub_add_cancel (le_of_lt hgt);exact z true (y0*r-s*Q0) (by omega)
      (by rw[abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le_of_lt hgt))];linarith [show ((y0*r-s*Q0:ℕ):ℝ)+(s:ℝ)*Q0=(y0:ℝ)*r by exact_mod_cast hs])
      (Or.inl rfl) (by simp;omega)
theorem legendre_cf_recovery (y Q s r:ℕ) (hQ:1<=Q) (hr:1<=r) (hcop:Nat.gcd s r=1) (happrox:|(y:ℝ)/(Q:ℝ)-(s:ℝ)/(r:ℝ)|<1/(2*(r:ℝ)^2)):∃ (full:List ℕ) (k:ℕ),1<=k/\k<=full.length/\(∀ a∈full.tail,1<=a)/\cf full=(y/Nat.gcd y Q,Q/Nat.gcd y Q)/\cf (List.take k full)=(s,r):=by obtain ⟨k,f,d,b⟩:=legendre_cf_recovery_euclid y Q s r hQ hr hcop happrox;have c:=_y y Q hQ;obtain ⟨_,ht,g,_,_⟩:=_u (Q/y.gcd Q) (y/y.gcd Q) (div_pos (le_of_dvd (by omega) (_gR y Q)) (gcd_pos_of_pos_right y (by omega))) (_x y Q hQ);exact ⟨euclidCF y Q,k,f,d,c▸ht,c▸g,b⟩
lemma two_mul_mod_lt {a b:ℕ} (hb:0<b) (hlt:b<a):2*(a % b)<a:=by
 by_cases h:2*b<=a
 . have:=mod_lt a hb;omega
 . have c:a/b=1:=(by have:=div_pos (le_of_lt hlt) hb;have:=Nat.div_lt_of_lt_mul (by omega:a<b*2);omega);have d:=div_add_mod a b;rw[c,mul_one] at d;omega
theorem euclidCF_length_le (W y Q:ℕ) (hW:1<=W) (hQ:Q<2^W):(euclidCF y Q).length<=2*W:=by
 induction W generalizing y Q with
 | zero=>omega
 | succ W ih=>
  cases Q with
  | zero=>simp[euclidCF]
  | succ Q'=>
   rw[euclidCF];by_cases a:y % (Q'+1)=0
   . simp[a];omega
   . simp only[a,↓reduceIte,length_cons];set r2:=y % (Q'+1);have c:0<r2:=(by omega);have d:r2<Q'+1:=mod_lt y (succ_pos Q');obtain ⟨r2',hr2'⟩:∃ r2',r2=r2'+1:=⟨r2-1,by omega⟩;rw[hr2',euclidCF,<-hr2'];by_cases b:(Q'+1) % r2=0
     . simp only[b,↓reduceIte,List.length_singleton];omega
     . simp only[b,↓reduceIte,length_cons];have g:1<=W:=by
        rcases W with _ | W'
        . have:Q'+1<2:=(by simpa using hQ);omega
        . exact succ_pos W'
       have f:(Q'+1) % r2<2^W:=by have:=two_mul_mod_lt c d;have:2^(W+1)=2*2^W:=(by ring);omega
       have:=ih r2 ((Q'+1) % r2) g f;omega
private lemma _z (l1 l2:List ℕ) (hp:∀ x∈l2,1<=x):(cfMat l1).2.1<=(cfMat (l1++l2)).2.1:=by
 induction l2 generalizing l1 with
 | nil=>simp
 | cons a l2 ih=>
  have b:=hp a (by simp);simpa[List.append_assoc] using le_trans (by rw[_q];dsimp only;nlinarith:(cfMat l1).2.1<=(cfMat (l1++[a])).2.1) (ih (l1++[a]) (λ x hx=>hp x (mem_cons_of_mem a hx)))
def cfExtractStep (Q a X:ℕ) (st:ℕ×ℕ×ℕ×ℕ×ℕ):ℕ×ℕ×ℕ×ℕ×ℕ:=
 let (r0,r1,qp,qc,cand):=st
 if r1=0 then st else
  let qn:=min (min ((r0/r1)*qc) (Q+1)+qp) (Q+1);let cand':=if 1<qn/\qn<X/\qn % 2=0 then
   let pw:=a^(qn/2) % X;if 1<pw then let g:=(pw-1).gcd X;if 1<g/\g<X then g else cand else cand else cand
  (r1,r0 % r1,qc,qn,cand')
def cfExtractFn (steps y Q a X:ℕ):ℕ:=((cfExtractStep Q a X)^[steps] (y,Q,1,0,0)).2.2.2.2
private lemma _A (t Q a X:ℕ) (st:ℕ×ℕ×ℕ×ℕ×ℕ) (hv:1<st.2.2.2.2/\st.2.2.2.2<X/\st.2.2.2.2∣X):let c:=((cfExtractStep Q a X)^[t] st).2.2.2.2;1<c/\c<X/\c∣X:=by
 induction t generalizing st with
 | zero=>exact hv
 | succ t ih=>
  rw[Function.iterate_succ_apply];apply ih;rcases st with ⟨r0,r1,qp,qc,cand⟩;dsimp only[cfExtractStep] at hv ⊢;split_ifs with h0 h1 h2 h3<;>first | exact hv | exact ⟨h3.1,h3.2,_gR _ _⟩
private lemma _B (Q a X:ℕ) (t:ℕ):∀ r0 r1 qp qc n o,t<=(euclidCF r0 r1).length->(∀ x∈(euclidCF r0 r1).tail,1<=x)->qc=(cfMat o).2.1->qp=(cfMat o).2.2->(cfMat (o++(euclidCF r0 r1).take t)).2.1<=Q->let st:=(cfExtractStep Q a X)^[t] (r0,r1,qp,qc,n);st.2.2.2.1=(cfMat (o++(euclidCF r0 r1).take t)).2.1/\st.2.2.1=(cfMat (o++(euclidCF r0 r1).take t)).2.2/\(t<(euclidCF r0 r1).length->st.2.1≠0):=by
 induction t with
 | zero=>intro r0 r1 qp qc n o _ _ c f _;exact ⟨by simpa using c,by simpa using f,λ h h0=>by subst h0;simp[euclidCF] at h⟩
 | succ t ih=>
  intro r0 r1 qp qc n o hle htl c f hqQ;cases r1 with
  | zero=>simp[euclidCF] at hle
  | succ r1'=>
   rw[euclidCF] at hle htl hqQ ⊢;set b:=r0/(r1'+1);have l:=_q o b;have hqc':b*qc+qp=(cfMat (o++[b])).2.1:=(by rw[l,c,f]);have hqp':qc=(cfMat (o++[b])).2.2:=(by rw[l,c]);have d:b*qc+qp<=Q->(cfExtractStep Q a X)^[t+1] (r0,r1'+1,qp,qc,n) =
     (cfExtractStep Q a X)^[t] (r1'+1,r0 % (r1'+1),qc,b*qc+qp,(cfExtractStep Q a X (r0,r1'+1,qp,qc,n)).2.2.2.2):=λ hq1=>by
    rw[Function.iterate_succ_apply];dsimp only[cfExtractStep];simp[show min (min (b*qc) (Q+1)+qp) (Q+1)=b*qc+qp by omega,b]
   by_cases g:r0 % (r1'+1)=0
   . simp only[g,↓reduceIte,List.length_singleton] at hle hqQ ⊢;have m:t=0:=(by omega);subst m;rw[d (by rw[hqc'];simpa using hqQ)];simp only[Function.iterate_zero,id_eq,List.take_succ_cons,List.take_zero,lt_self_iff_false,IsEmpty.forall_iff,and_true];exact ⟨hqc',hqp'⟩
   . simp only[g,↓reduceIte,length_cons,List.tail_cons] at hle htl hqQ ⊢;have j:o++(b :: euclidCF (r1'+1) (r0 % (r1'+1))).take (t+1)=(o++[b])++(euclidCF (r1'+1) (r0 % (r1'+1))).take t:=(by simp[List.append_assoc]);rw[j] at hqQ ⊢;rw[d (by rw[hqc'];exact le_trans (_z (o++[b]) _ λ x hx=>htl x (List.mem_of_mem_take hx)) hqQ)];have k:=ih (r1'+1) (r0 % (r1'+1)) qc (b*qc+qp) (cfExtractStep Q a X (r0,r1'+1,qp,qc,n)).2.2.2.2 (o++[b]) (by omega) (λ x hx=>htl x (List.mem_of_mem_tail hx)) hqc' hqp' hqQ;exact ⟨k.1,k.2.1,λ hlt=>k.2.2 (by omega)⟩
theorem cfExtractFn_finds_factor (W y Q a X s r:ℕ) (hW:1<=W) (hQ1:1<=Q) (hQlt:Q<2^W) (hX:3<=X) (hcop_a:Nat.gcd a X=1) (hr1:1<=r) (hr_lt:r<X) (hr_even:r % 2=0) (hpow:a^r % X=1) (hne1:a^(r/2) % X≠1) (hneneg1:a^(r/2) % X≠X-1) (hcop_sr:Nat.gcd s r=1) (happrox:|(y:ℝ)/(Q:ℝ)-(s:ℝ)/(r:ℝ)|<1/(2*(r:ℝ)^2)):let g:=cfExtractFn (2*W) y Q a X;1<g/\g<X/\g∣X:=by
 set c:=cfExtractStep Q a X;obtain ⟨k,h6,f,p⟩:=legendre_cf_recovery_euclid y Q s r hQ1 hr1 hcop_sr happrox;have h5:k<=2*W:=le_trans f (euclidCF_length_le W y Q hW hQlt);have q:=_y y Q hQ1;obtain ⟨_,d,n,_,_⟩:=_u (Q/y.gcd Q) (y/y.gcd Q) (div_pos (le_of_dvd (by omega) (_gR y Q)) (gcd_pos_of_pos_right y (by omega))) (_x y Q hQ1);rw[<-q] at d n;have b:∀ j,1<=j->j<=(euclidCF y Q).length->(cfMat ((euclidCF y Q).take j)).2.1<=Q:=λ j hj1 hjle=>by
  have v:∀ x∈(euclidCF y Q).drop j,1<=x:=λ x hx=>by
   cases hl:euclidCF y Q with
   | nil=>rw[hl] at hjle;simp at hjle;omega
   | cons u t=>rw[hl] at hx d;obtain ⟨j',rfl⟩:∃ j',j=j'+1:=⟨j-1,by omega⟩;exact d x (List.mem_of_mem_drop (by simpa using hx))
  have w:=_z ((euclidCF y Q).take j) ((euclidCF y Q).drop j) v;rw[List.take_append_drop,_o (euclidCF y Q),n] at w;exact le_trans w (Nat.div_le_self Q _)
 rw[show cfExtractFn (2*W) y Q a X=(c^[2*W-k] (c^[k] (y,Q,1,0,0))).2.2.2.2 by
  unfold cfExtractFn;conv_lhs=>rw[show 2*W=(2*W-k)+k by omega,Function.iterate_add_apply]]
 apply _A
 obtain ⟨k',rfl⟩:∃ k',k=k'+1:=⟨k-1,by omega⟩;have l:=_B Q a X (k'+1) y Q 1 0 0 [] f d rfl rfl (by simpa using b (k'+1) (by omega) f);have o:=_B Q a X k' y Q 1 0 0 [] (by omega) d rfl rfl (by cases k' with | zero=>simp[cfMat] | succ j=>simpa using b (j+1) (by omega) (by omega));rw[Function.iterate_succ_apply'] at l ⊢;set st:=c^[k'] (y,Q,1,0,0);rcases hst:st with ⟨r0,r1,qp,qc,cand⟩;have m:r1≠0:=by have h:=o.2.2 (by omega);simpa[st,c,hst] using h
 have z:min (min ((r0/r1)*qc) (Q+1)+qp) (Q+1)=r:=by have h1:=l.1;simp only[st,c,hst,cfExtractStep,m,↓reduceIte,List.nil_append] at h1;rw[h1,_o,p]
 obtain ⟨h0,h2,h3,h4⟩:=gcd_sub_one_nontrivial hX hcop_a hr1 hr_even hpow hne1 hneneg1;simp only[c,cfExtractStep,m,↓reduceIte,z,show 1<r by omega,hr_lt,hr_even,and_self,h0,h2,h3,h4]
section KitaevQuantum
open PEqualBQP PEqualBQP.UniformLanguages
open PEqualBQP.UniformLanguages.QGate (H T)
private lemma _C (b:Fin 2):b=0\/b=1:=by fin_cases b<;>simp
lemma omega_sq:omega^2=I:=by
 have a:(sqrt 2:ℂ)^2=2:=by exact_mod_cast sq_sqrt (by norm_num:(0:ℝ)<=2)
 simp only[omega,div_pow];rw[a,add_sq,one_pow,I_sq];ring
lemma omega_pow_six:omega^6=-I:=by
 calc omega^6=(omega^2)^3:=by ring
  _=I^2*I:=by rw[omega_sq];ring
  _=-I:=by rw[I_sq];ring
lemma runQ_append {w:ℕ} (g1 g2:List (QGate w)) (ψ:Amp w):runQ (g1++g2) ψ=runQ g2 (runQ g1 ψ):=List.foldl_append
lemma runQ_add {w:ℕ} (gs:List (QGate w)) (ψ φ:Amp w):runQ gs (ψ+φ)=runQ gs ψ+runQ gs φ:=by
 induction gs generalizing ψ φ with | nil=>rfl | cons g gs ih=>simp only[runQ,List.foldl_cons,Matrix.mulVec_add];exact ih _ _
lemma runQ_smul {w:ℕ} (gs:List (QGate w)) (c:ℂ) (ψ:Amp w):runQ gs (c•ψ)=c•runQ gs ψ:=by
 induction gs generalizing ψ with | nil=>rfl | cons g gs ih=>simp only[runQ,List.foldl_cons,Matrix.mulVec_smul];exact ih _
lemma runQ_sum {w:ℕ} {ι:Type*} (gs:List (QGate w)) (s:Finset ι) (f:ι->Amp w):runQ gs (∑ i∈s,f i)=∑ i∈s,runQ gs (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only[sum_empty];conv_lhs=>rw[show (0:Amp w)=(0:ℂ)•(0:Amp w) from (zero_smul ℂ _).symm];rw[runQ_smul,zero_smul]
 | insert a s ha ih=>rw[sum_insert ha,runQ_add,ih,sum_insert ha]
lemma runQ_H_apply {w:ℕ} (q:Fin w) (ψ:Amp w) (y:Bits w):(H q).mat.mulVec ψ y=(ψ (update y q 0)+(if y q=0 then 1 else -1)*ψ (update y q 1))/(sqrt 2:ℂ):=by
 classical
 set y0:=update y q 0;set y1:=update y q 1;have d:y0≠y1:=λ h=>by have:=congrFun h q;simp[y0,y1] at this
 have b:(H q).mat.mulVec ψ y=∑ x∈({y0,y1}:Finset (Bits w)),(H q).mat y x*ψ x:=by
  change ∑ x:Bits w,(H q).mat y x*ψ x=_
  symm;refine sum_subset (subset_univ _) λ x _ hx=>?_
  simp only[mem_insert,mem_singleton,not_or] at hx;have c:¬ ∀ j,j≠q->y j=x j:=λ hall=>by
   rcases _C (x q) with h | h
   . exact hx.1 (funext λ j=>by by_cases a:j=q<;>simp[y0,a,h,hall])
   . exact hx.2 (funext λ j=>by by_cases a:j=q<;>simp[y1,a,h,hall])
  simp[QGate.mat,Gate.mat,onQubit,c]
 rw[b,sum_pair d];have f:∀ j,j≠q->y j=y0 j:=λ j a=>by simp[y0,a]
 have g:∀ j,j≠q->y j=y1 j:=λ j a=>by simp[y1,a]
 simp only[QGate.mat,Gate.mat,onQubit,Matrix.of_apply,show y0 q=0 by simp[y0],show y1 q=1 by simp[y1]];rw[ite_eq_left_iff.mpr (λ h=>absurd f h),ite_eq_left_iff.mpr (λ h=>absurd g h)];rcases _C (y q) with h | h<;>rw[h]<;>simp[matH]<;>ring
lemma runQ_T_apply {w:ℕ} (q:Fin w) (ψ:Amp w) (y:Bits w):(T q).mat.mulVec ψ y=(if y q=0 then 1 else omega)*ψ y:=by
 classical
 change ∑ x:Bits w,(T q).mat y x*ψ x=_;rw[sum_eq_single y]
 . rcases _C (y q) with h | h<;>simp[QGate.mat,Gate.mat,onQubit,matT,h]
 . intro x _ hxy;by_cases a:∀ j,j≠q->y j=x j
   . have c:y q≠x q:=λ hq=>hxy (funext λ j=>by
      by_cases b:j=q
      . subst b;exact hq.symm
      . exact (a j b).symm)
     have d:matT (y q) (x q)=0:=(by rcases _C (y q) with ha | ha<;>rcases _C (x q) with hb | hb<;>simp_all [matT]);simp[QGate.mat,Gate.mat,onQubit,d]
   . simp[QGate.mat,Gate.mat,onQubit,a]
 . simp
lemma runQ_T6_apply {w:ℕ} (q:Fin w) (ψ:Amp w) (y:Bits w):runQ (List.replicate 6 (T q)) ψ y=(if y q=0 then 1 else -I)*ψ y:=by
 simp only[List.replicate,runQ,List.foldl_cons,List.foldl_nil,runQ_T_apply];split_ifs
 . ring
 . calc omega*(omega*(omega*(omega*(omega*(omega*ψ y)))))=omega^6*ψ y:=by ring
    _=-I*ψ y:=by rw[omega_pow_six]
def shiftQ {w:ℕ} (q:Fin w) (b:Fin 2) (φ:Amp w):Amp w:=λ y=>if y q=b then φ (update y q 0) else 0
def cosGadget {w:ℕ} (q:Fin w) (U:List (QGate w)):List (QGate w):=[H q]++U++[H q]
def sinGadget {w:ℕ} (q:Fin w) (U:List (QGate w)):List (QGate w):=[H q]++U++List.replicate 6 (T q)++[H q]
private lemma _D {w:ℕ} (q:Fin w) (a b:ℂ) (φ:Amp w):runQ [H q] (a•shiftQ q 0 φ+b•shiftQ q 1 φ)=((a+b)/(sqrt 2:ℂ))•shiftQ q 0 φ+((a-b)/(sqrt 2:ℂ))•shiftQ q 1 φ:=by
 funext y
 simp only[runQ,List.foldl_cons,List.foldl_nil,runQ_H_apply,shiftQ,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
  update_self,update_idem,show (1:Fin 2)≠0 by decide,show (0:Fin 2)≠1 by decide,↓reduceIte,mul_zero,add_zero,zero_add]
 rcases _C (y q) with h | h<;>simp[h]<;>ring
private lemma _E {w:ℕ} (q:Fin w) (c:ℂ) (φ:Amp w):runQ [H q] ((1/(sqrt 2:ℂ))•((1:ℂ)•shiftQ q 0 φ+c•shiftQ q 1 φ))=((1+c)/2)•shiftQ q 0 φ+((1-c)/2)•shiftQ q 1 φ:=by
 have a:(sqrt 2:ℂ)*(sqrt 2:ℂ)=2:=by exact_mod_cast mul_self_sqrt (by norm_num:(0:ℝ)<=2)
 rw[runQ_smul,_D,smul_add,smul_smul,smul_smul,div_mul_div_comm,one_mul,a,div_mul_div_comm,one_mul,a]
private lemma _F {w:ℕ} (q:Fin w) (φ:Amp w):runQ [H q] (shiftQ q 0 φ)=(1/(sqrt 2:ℂ))•(shiftQ q 0 φ+shiftQ q 1 φ):=by have h:=_D q 1 0 φ;simp only[one_smul,zero_smul,add_zero,sub_zero] at h;rw[h,smul_add]
theorem runQ_cosGadget {w:ℕ} (q:Fin w) (U:List (QGate w)) (ζ:ℂ) (φ:Amp w) (h0:runQ U (shiftQ q 0 φ)=shiftQ q 0 φ) (h1:runQ U (shiftQ q 1 φ)=ζ•shiftQ q 1 φ):runQ (cosGadget q U) (shiftQ q 0 φ)=((1+ζ)/2)•shiftQ q 0 φ+((1-ζ)/2)•shiftQ q 1 φ:=by rw[cosGadget,runQ_append,runQ_append,_F,runQ_smul,runQ_add,h0,h1,show shiftQ q 0 φ+ζ•shiftQ q 1 φ=(1:ℂ)•shiftQ q 0 φ+ζ•shiftQ q 1 φ by simp];exact _E q ζ φ
theorem runQ_sinGadget {w:ℕ} (q:Fin w) (U:List (QGate w)) (ζ:ℂ) (φ:Amp w) (h0:runQ U (shiftQ q 0 φ)=shiftQ q 0 φ) (h1:runQ U (shiftQ q 1 φ)=ζ•shiftQ q 1 φ):runQ (sinGadget q U) (shiftQ q 0 φ)=((1-I*ζ)/2)•shiftQ q 0 φ+((1+I*ζ)/2)•shiftQ q 1 φ:=by
 have a:runQ (List.replicate 6 (T q)) (shiftQ q 0 φ+ζ•shiftQ q 1 φ)=(1:ℂ)•shiftQ q 0 φ+(-I*ζ)•shiftQ q 1 φ:=by
  funext y;rw[runQ_T6_apply];simp only[shiftQ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rcases _C (y q) with h | h
  . simp[h]
  . simp[h];ring
 rw[sinGadget,runQ_append,runQ_append,runQ_append,_F,runQ_smul,runQ_add,h0,h1,runQ_smul,a,_E q (-I*ζ) φ,
  show (1+-I*ζ)/2=(1-I*ζ)/2 by ring,show (1 - -I*ζ)/2=(1+I*ζ)/2 by ring]
private lemma _G (c s θ:ℝ) (h:c^2+s^2=1):normSq ((1+((c:ℂ)+(s:ℂ)*I)*Complex.exp ((θ:ℂ)*I))/2)=(1+c*cos θ-s*sin θ)/2:=by rw[exp_mul_I,<-ofReal_cos,<-ofReal_sin,Complex.normSq_apply];simp only[Complex.div_ofNat_re,Complex.div_ofNat_im,add_re,add_im,one_re,one_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im];nlinarith [Real.cos_sq_add_sin_sq θ]
theorem normSq_cos_amp (θ:ℝ):
  let ζ:=Complex.exp ((θ:ℂ)*I);normSq ((1+ζ)/2)=(1+cos θ)/2/\normSq ((1-ζ)/2)=(1-cos θ)/2:=
 ⟨by simpa using _G 1 0 θ (by norm_num),by simpa[sub_eq_add_neg] using _G (-1) 0 θ (by norm_num)⟩
theorem normSq_sin_amp (θ:ℝ):
  let ζ:=Complex.exp ((θ:ℂ)*I);normSq ((1-I*ζ)/2)=(1+sin θ)/2/\normSq ((1+I*ζ)/2)=(1-sin θ)/2:=
 ⟨by simpa[sub_eq_add_neg] using _G 0 (-1) θ (by norm_num),by simpa using _G 0 1 θ (by norm_num)⟩
private noncomputable def _H (x:ℝ):ℂ:=Complex.exp (((2*pi*x:ℝ):ℂ)*I)
private lemma _I (x y:ℝ):_H (x+y)=_H x*_H y:=by simp only[_H,<-Complex.exp_add];congr 1;push_cast;ring
private lemma _J (x y:ℝ):_H (x-y)=_H x/_H y:=by simp only[_H,<-Complex.exp_sub];congr 1;push_cast;ring
private lemma _K (x:ℝ):star (_H x)=_H (-x):=by simp only[_H,Complex.star_def,<-Complex.exp_conj,map_mul,conj_ofReal,Complex.conj_I];congr 1;push_cast;ring
private lemma _L (x:ℝ) (n:ℕ):_H x^n=_H (n*x):=by simp only[_H,<-Complex.exp_nat_mul];congr 1;push_cast;ring
private lemma _M (k:ℕ):_H (k:ℝ)=1:=by
 rw[_H,exp_mul_I,<-ofReal_cos,<-ofReal_sin]
 rw[show cos (2*pi*k)=1 by simpa[mul_comm] using Real.cos_add_int_mul_two_pi 0 (k:ℤ),
  show sin (2*pi*k)=0 by simpa[mul_comm] using Real.sin_add_int_mul_two_pi 0 (k:ℤ)];simp
private lemma _N {r k:ℕ} (hr:0<r) (n:¬ r∣k):_H ((k:ℝ)/r)≠1:=by
 intro heq;have a:=congrArg Complex.re heq;rw[_H,exp_mul_I,<-ofReal_cos,<-ofReal_sin] at a;simp only[add_re,mul_re,I_re,I_im,ofReal_re,ofReal_im,one_re,mul_zero] at a;set m:=k % r;set q:=k/r;have l:0<m:=_pz λ h0=>n (dvd_of_mod_eq_zero h0);have f:m<r:=mod_lt k hr;have g:(0:ℝ)<r:=by positivity
 have d:(k:ℝ)=r*q+m:=by exact_mod_cast (div_add_mod k r).symm
 have b:cos (2*pi*m/r)=1:=by have j:2*pi*((k:ℝ)/r)=2*pi*m/r+((q:ℤ):ℝ)*(2*pi):=(by rw[d];push_cast;field_simp;ring);rw[j,Real.cos_add_int_mul_two_pi] at a;linarith
 set θ:=2*pi*m/r;have c:=pi_pos;have hθp:0<θ:=by positivity
 have hθl:θ<2*pi:=by dsimp[θ];rw[div_lt_iff₀ g];nlinarith [show (m:ℝ)<r by exact_mod_cast f]
 by_cases h:θ<=pi
 . have:=strictAntiOn_cos (Set.left_mem_Icc.mpr c.le) ⟨hθp.le,h⟩ hθp;rw[Real.cos_zero,b] at this;exact lt_irrefl 1 this
 . have:=strictAntiOn_cos (Set.left_mem_Icc.mpr c.le) ⟨by linarith,by linarith⟩ (by linarith:(0:ℝ)<2*pi-θ);rw[Real.cos_zero,Real.cos_two_pi_sub,b] at this;exact lt_irrefl 1 this
private lemma _O {r:ℕ} (hr:0<r) (k:ℕ):∑ t:Fin r,_H (((k*t.val:ℕ):ℝ)/r)=if r∣k then (r:ℂ) else 0:=by
 rw[Fin.sum_univ_eq_sum_range (λ t=>_H (((k*t:ℕ):ℝ)/r))];have a:∀ t:ℕ,_H (((k*t:ℕ):ℝ)/r)=_H ((k:ℝ)/r)^t:=λ t=>by rw[_L];congr 1;push_cast;ring
 simp only[a];split_ifs with hd
 . obtain ⟨q,rfl⟩:=hd;have b:_H (((r*q:ℕ):ℝ)/r)=1:=(by rw[show ((r*q:ℕ):ℝ)/r=(q:ℝ) by have:(r:ℝ)≠0:=(by positivity);push_cast;field_simp];exact _M q);rw[b];simp
 . rw[geom_sum_eq (_N hr hd),<-a r,show ((k*r:ℕ):ℝ)/r=(k:ℝ) by have:(r:ℝ)≠0:=(by positivity);push_cast;field_simp,_M,sub_self,zero_div]
noncomputable def eigenPhase (r s t:ℕ):ℂ:=_H (-(((s*t:ℕ):ℝ)/r))
noncomputable def eigenstate {w r:ℕ} (enc:Fin r->Bits w) (s:Fin r):Amp w:=(1/(sqrt r:ℂ))•∑ t:Fin r,eigenPhase r s.val t.val•ket (enc t)
private lemma _P {r:ℕ} (hr:0<r) (k:ℕ):∑ t:Fin r,eigenPhase r k t.val=if r∣k then (r:ℂ) else 0:=by
 calc ∑ t:Fin r,eigenPhase r k t.val=star (∑ t:Fin r,_H (((k*t.val:ℕ):ℝ)/r)):=by rw[star_sum];exact sum_congr rfl λ t _=>(_K _).symm
  _=if r∣k then (r:ℂ) else 0:=by rw[_O hr k];split_ifs<;>simp
theorem eigenstate_ket0_decomp {w r:ℕ} (hr:0<r) (enc:Fin r->Bits w):(1/(sqrt r:ℂ))•∑ s:Fin r,eigenstate enc s=ket (enc ⟨0,hr⟩):=by
 have b:(sqrt r:ℂ)*(sqrt r:ℂ)=r:=by exact_mod_cast mul_self_sqrt (by positivity:(0:ℝ)<=r)
 have c:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 funext y;simp only[eigenstate,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,<-mul_sum];rw[sum_comm]
 have d:∀ t:Fin r,∑ s:Fin r,eigenPhase r s.val t.val*ket (enc t) y=(if t=⟨0,hr⟩ then (r:ℂ) else 0)*ket (enc t) y:=λ t=>by rw[<-sum_mul,show (∑ s:Fin r,eigenPhase r s.val t.val)=∑ s:Fin r,eigenPhase r t.val s.val from sum_congr rfl λ s _=>by simp[eigenPhase,mul_comm s.val t.val],_P hr t.val];have a:r∣t.val↔t=⟨0,hr⟩:=⟨λ hd=>Fin.ext (by by_contra h;have:=le_of_dvd (_pz h) hd;omega),λ h=>h▸dvd_zero r⟩;simp[a]
 simp only[d,ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte];rw[<-mul_assoc,<-mul_assoc,div_mul_div_comm,one_mul,b,one_div_mul_cancel c,one_mul]
private lemma _Q {w r:ℕ} (enc:Fin r->Bits w) (g:Injective enc) (a b:Fin r->ℂ):dotProduct (star (∑ t:Fin r,a t•ket (enc t))) (∑ t':Fin r,b t'•ket (enc t'))=∑ t:Fin r,star (a t)*b t:=by
 classical
 have d:∀ (c:Fin r->ℂ) t,(∑ t':Fin r,c t'•ket (enc t')) (enc t)=c t:=λ c t=>by
  simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ket];rw[sum_eq_single t]
  . simp
  . intro t' _ ht';simp[g.ne ht'.symm]
  . simp
 change ∑ y:Bits w,_=_;rw[<-sum_subset (subset_univ (univ.image enc))]
 . rw[sum_image (λ _ _ _ _ h=>g h)];exact sum_congr rfl λ t _=>by simp only[Pi.star_apply,d]
 . intro y _ hy;have f:(∑ t':Fin r,b t'•ket (enc t')) y=0:=by
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ket];exact sum_eq_zero λ t' _=>by simp[show y≠enc t' from λ h=>hy (mem_image.mpr ⟨t',mem_univ _,h.symm⟩)]
   simp[f]
theorem eigenstate_orthonormal {w r:ℕ} (hr:0<r) (enc:Fin r->Bits w) (hinj:Injective enc) (s s':Fin r):dotProduct (star (eigenstate enc s)) (eigenstate enc s')=if s=s' then 1 else 0:=by
 have c:(sqrt r:ℂ)*(sqrt r:ℂ)=r:=by exact_mod_cast mul_self_sqrt (by positivity:(0:ℝ)<=r)
 have d:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
 have a:dotProduct (star (eigenstate enc s)) (eigenstate enc s')=(1/(r:ℂ))*∑ t:Fin r,star (eigenPhase r s.val t.val)*eigenPhase r s'.val t.val:=by simp only[eigenstate,star_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,_Q enc hinj];rw[show star (1/(sqrt r:ℂ))=1/(sqrt r:ℂ) by simp[conj_ofReal],<-mul_assoc,div_mul_div_comm,one_mul,c]
 rw[a];have g:∀ t:Fin r,star (eigenPhase r s.val t.val)*eigenPhase r s'.val t.val=_H ((((s.val+(r-s'.val))*t.val:ℕ):ℝ)/r):=λ t=>by rw[eigenPhase,eigenPhase,_K,neg_neg,<-_I];have hs':((r-s'.val:ℕ):ℝ)=r-s'.val:=(by have:((r-s'.val:ℕ):ℝ)+s'.val=r:=(by exact_mod_cast sub_add_cancel (le_of_lt s'.isLt));linarith);rw[show ((s.val*t.val:ℕ):ℝ)/r+-(((s'.val*t.val:ℕ):ℝ)/r)=(((s.val+(r-s'.val))*t.val:ℕ):ℝ)/r-(t.val:ℝ) by have:(r:ℝ)≠0:=(by positivity);push_cast;rw[hs'];field_simp;ring,_J,_M,div_one]
 simp only[g,_O hr (s.val+(r-s'.val))];have b:r∣s.val+(r-s'.val)↔s=s':=⟨λ ⟨q,hq⟩=>Fin.ext (by have:=s.isLt;have:=s'.isLt;have:=sub_add_cancel (le_of_lt s'.isLt);have f:q=1:=(by nlinarith);rw[f,mul_one] at hq;omega),λ h=>h▸⟨1,by omega⟩⟩;simp only[b];split_ifs
 . field_simp[d]
 . simp
theorem eigenstate_perm_action {w r:ℕ} (hr:0<r) (enc:Fin r->Bits w) (step:ℕ) (U:List (QGate w)) (s:Fin r) (hU:∀ t:Fin r,runQ U (ket (enc t))=ket (enc ⟨(t.val+step) % r,mod_lt _ hr⟩)):runQ U (eigenstate enc s)=_H (((s.val*step:ℕ):ℝ)/r)•eigenstate enc s:=by
 set ζ:=_H (((s.val*step:ℕ):ℝ)/r);rw[eigenstate,runQ_smul,runQ_sum];simp only[runQ_smul,hU];let f:Fin r->Fin r:=λ t=>⟨(t.val+step) % r,mod_lt _ hr⟩;have a:Bijective f:=Finite.injective_iff_bijective.mp λ t1 t2 h=>by
  have j:(t1.val+step) % r=(t2.val+step) % r:=congrArg Fin.val h;have k:(step+(r-step % r)) % r=0:=(by have:=div_add_mod step r;have:=mod_lt step hr;rw[show step+(r-step % r)=r*(step/r+1) by rw[mul_add,mul_one];omega,Nat.mul_mod_right]);have c:∀ x,(x+step+(r-step % r)) % r=x % r:=λ x=>by rw[add_assoc,add_mod,k,add_zero,Nat.mod_mod]
  have d:t1.val % r=t2.val % r:=(by rw[<-c t1.val,<-c t2.val,add_mod (t1.val+step),j,<-add_mod]);rw[mod_eq_of_lt t1.isLt,mod_eq_of_lt t2.isLt] at d;exact Fin.ext d
 have g:∀ t:Fin r,eigenPhase r s.val t.val=ζ*eigenPhase r s.val (f t).val:=λ t=>by dsimp only[ζ,eigenPhase,f];rw[<-_I];have l:(t.val:ℝ)+step=r*((t.val+step)/r:ℕ)+((t.val+step) % r:ℕ):=(by exact_mod_cast (div_add_mod (t.val+step) r).symm);rw[show -(((s.val*t.val:ℕ):ℝ)/r)=(((s.val*step:ℕ):ℝ)/r+-(((s.val*((t.val+step) % r):ℕ):ℝ)/r))-((s.val*((t.val+step)/r):ℕ):ℝ) by have:(r:ℝ)≠0:=(by positivity);push_cast;field_simp;nlinarith,_J,_M,div_one]
 have b:∑ t:Fin r,eigenPhase r s.val t.val•ket (enc (f t))=ζ•∑ t':Fin r,eigenPhase r s.val t'.val•ket (enc t'):=by
  rw[smul_sum]
  calc ∑ t:Fin r,eigenPhase r s.val t.val•ket (enc (f t))=∑ t:Fin r,(ζ*eigenPhase r s.val (f t).val)•ket (enc (f t)):=sum_congr rfl λ t _=>by rw[g t]
   _=∑ t':Fin r,(ζ*eigenPhase r s.val t'.val)•ket (enc t'):=Fintype.sum_bijective f a _ _ (λ _=>rfl)
   _=_:=sum_congr rfl λ t' _=>mul_smul _ _ _
 rw[b,smul_comm]
theorem orthonormal_normSq_sum {w:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι->Amp w) (c:ι->ℂ) (horth:∀ s s',dotProduct (star (e s)) (e s')=if s=s' then 1 else 0):∑ y:Bits w,normSq (∑ s:ι,c s*e s y)=∑ s:ι,normSq (c s):=by
 apply Complex.ofReal_injective;simp only[Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,map_sum,map_mul]
 calc ∑ y:Bits w,(∑ s:ι,(starRingEnd ℂ) (c s)*(starRingEnd ℂ) (e s y))*(∑ s':ι,c s'*e s' y)
    = ∑ y:Bits w,∑ s:ι,∑ s':ι,((starRingEnd ℂ) (c s)*c s')*((starRingEnd ℂ) (e s y)*e s' y):=sum_congr rfl λ y _=>by rw[sum_mul_sum];exact sum_congr rfl λ s _=>sum_congr rfl λ s' _=>by ring
  _=∑ s:ι,∑ s':ι,((starRingEnd ℂ) (c s)*c s')*(∑ y:Bits w,(starRingEnd ℂ) (e s y)*e s' y):=by rw[sum_comm];exact sum_congr rfl λ s _=>by rw[sum_comm];exact sum_congr rfl λ s' _=>(mul_sum _ _ _).symm
  _=∑ s:ι,∑ s':ι,((starRingEnd ℂ) (c s)*c s')*(if s=s' then 1 else 0):=sum_congr rfl λ s _=>sum_congr rfl λ s' _=>congrArg _ (horth s s')
  _=∑ s:ι,(starRingEnd ℂ) (c s)*c s:=sum_congr rfl λ s _=>by simp
private lemma _R {α:Type*} [AddCommMonoid α] {K:ℕ} (f:Bits (K+1)->α):∑ v:Bits (K+1),f v=∑ v:Bits K,(f (Fin.cons 0 v)+f (Fin.cons 1 v)):=by let e:=Fin.consEquiv (λ _:Fin (K+1)=>Fin 2);rw[<-Fintype.sum_equiv e (λ bv=>f (e bv)) f (λ _=>rfl),Fintype.sum_prod_type,Fin.sum_univ_two,sum_add_distrib];rfl
noncomputable def setBits {w m:ℕ} (qs:Fin m->Fin w) (v:Bits m) (x:Bits w):Bits w:=
 λ q=>by classical exact if h:∃ i,q=qs i then v h.choose else x q
lemma setBits_apply_eq {w m:ℕ} (qs:Fin m->Fin w) (hinj:Injective qs) (v:Bits m) (x:Bits w) (i:Fin m):setBits qs v x (qs i)=v i:=by
 classical
 unfold setBits;split_ifs with h
 . exact congrArg v (hinj h.choose_spec.symm)
 . exact absurd ⟨i,rfl⟩ h
lemma setBits_apply_ne {w m:ℕ} (qs:Fin m->Fin w) (v:Bits m) (x:Bits w) (q:Fin w) (hq:∀ i,q≠qs i):setBits qs v x q=x q:=by
 classical
 unfold setBits;split_ifs with h
 . obtain ⟨i,hi⟩:=h;exact absurd hi (hq i)
 . rfl
private lemma _S {w m:ℕ} (qs:Fin (m+1)->Fin w) (d:Injective qs) (b:Fin 2) (v:Bits m) (x:Bits w):setBits (qs∘Fin.succ) v (update x (qs 0) b)=setBits qs (Fin.cons b v) x:=by
 funext q
 by_cases c:q=qs 0
 . subst c;rw[setBits_apply_ne (qs∘Fin.succ) _ _ _ (λ i h=>absurd (d h) (Fin.succ_ne_zero i).symm),update_self,setBits_apply_eq qs d];rfl
 . by_cases a:∃ i:Fin m,q=qs i.succ
   . obtain ⟨i,rfl⟩:=a;change setBits (qs∘Fin.succ) v (update x (qs 0) b) ((qs∘Fin.succ) i)=setBits qs (Fin.cons b v) x (qs i.succ);rw[setBits_apply_eq (qs∘Fin.succ) (d.comp (Fin.succ_injective m)) v _ i,setBits_apply_eq qs d];rfl
   . push Not at a;rw[setBits_apply_ne (qs∘Fin.succ) _ _ q (λ i=>a i),update_of_ne c,setBits_apply_ne qs _ _ q λ i=>by cases i using Fin.cases with | zero=>exact c | succ j=>exact a j]
noncomputable def kitaevAmp (r s step:ℕ) (isSin:Bool) (b:Fin 2):ℂ:=
 let ζ:=_H (((s*step:ℕ):ℝ)/r)
 match isSin,b with | false,0=>(1+ζ)/2 | false,1=>(1-ζ)/2 | true,0=>(1-I*ζ)/2 | true,1=>(1+I*ζ)/2
noncomputable def kitaevProb (r s step:ℕ) (isSin:Bool) (b:Fin 2):ℝ:=
 let θ:=2*pi*((s*step:ℕ):ℝ)/r
 match isSin,b with | false,0=>(1+cos θ)/2 | false,1=>(1-cos θ)/2 | true,0=>(1+sin θ)/2 | true,1=>(1-sin θ)/2
lemma normSq_kitaevAmp (r s step:ℕ) (isSin:Bool) (b:Fin 2):normSq (kitaevAmp r s step isSin b)=kitaevProb r s step isSin b:=by
 set θ:=2*pi*((s*step:ℕ):ℝ)/r;have d:_H (((s*step:ℕ):ℝ)/r)=Complex.exp ((θ:ℂ)*I):=by simp only[_H,θ];rw[mul_div_assoc]
 have a:=normSq_cos_amp θ;have c:=normSq_sin_amp θ;cases isSin<;>fin_cases b<;>simp only[kitaevAmp,kitaevProb,d]
 . exact a.1
 . exact a.2
 . exact c.1
 . exact c.2
private lemma _T {w r:ℕ} (q0:Fin w) (enc:Fin r->Bits w) (hz:∀ t,enc t q0=0) (b:Fin 2) (s:Fin r):shiftQ q0 b (eigenstate enc s)=eigenstate (λ t=>update (enc t) q0 b) s:=by
 funext y;simp only[shiftQ,eigenstate,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,ket]
 by_cases a:y q0=b
 . simp only[a,↓reduceIte];congr 1;refine sum_congr rfl λ t _=>congrArg _ ?_;have d:update y q0 0=enc t↔y=update (enc t) q0 b:=
    ⟨λ h=>funext λ q=>by
      by_cases c:q=q0
      . subst c;simp[a]
      . rw[update_of_ne c,<-h,update_of_ne c],
     λ h=>by rw[h,update_idem];funext q;by_cases c:q=q0<;>simp[c,hz t]⟩
   simp[d]
 . simp only[a,↓reduceIte];symm;rw[mul_eq_zero];right;exact sum_eq_zero λ t _=>by simp[show y≠update (enc t) q0 b from λ h=>a (by rw[h,update_self])]
theorem kitaev_multi_eigenstate {w r m:ℕ} (hr:0<r) (qs:Fin m->Fin w) (hinj_q:Injective qs) (enc:Fin r->Bits w) (hzero:∀ t i,enc t (qs i)=0) (step:Fin m->ℕ) (isSin:Fin m->Bool) (U:Fin m->List (QGate w)) (hU0:∀ i (v:Bits m) (t:Fin r),v i=0->runQ (U i) (ket (setBits qs v (enc t)))=ket (setBits qs v (enc t))) (hU1:∀ i (v:Bits m) (t:Fin r),v i=1->runQ (U i) (ket (setBits qs v (enc t)))=ket (setBits qs v (enc ⟨(t.val+step i) % r,mod_lt _ hr⟩))) (s:Fin r):let G:Fin m->List (QGate w):=λ i=>if isSin i then sinGadget (qs i) (U i) else cosGadget (qs i) (U i);runQ ((List.ofFn G).flatten) (eigenstate enc s)=∑ v:Bits m,(∏ i:Fin m,kitaevAmp r s.val (step i) (isSin i) (v i))•eigenstate (λ t=>setBits qs v (enc t)) s:=by
 induction m generalizing enc with
 | zero=>
  dsimp only;rw[List.ofFn_zero,List.flatten_nil,show runQ [] (eigenstate enc s)=eigenstate enc s from rfl,Fintype.sum_unique];simp only[univ_eq_empty,prod_empty,one_smul];exact congrArg (λ e=>eigenstate e s) (funext λ t=>funext λ q=>(setBits_apply_ne qs _ (enc t) q λ i=>Fin.elim0 i).symm)
 | succ m ih=>
  dsimp only;rw[List.ofFn_succ,List.flatten_cons,runQ_append];let enc':Fin 2->Fin r->Bits w:=λ b t=>update (enc t) (qs 0) b;let qs':=qs∘Fin.succ;have hq':=hinj_q.comp (Fin.succ_injective m);have a:∀ b,shiftQ (qs 0) b (eigenstate enc s)=eigenstate (enc' b) s:=λ b=>_T (qs 0) enc (λ t=>hzero t 0) b s;have j:enc' 0=enc:=funext λ t=>funext λ q=>by by_cases n:q=qs 0<;>simp[enc',n,hzero t 0]
  have c:∀ b t,enc' b t=setBits qs (Fin.cons b (0:Bits m)) (enc t):=λ b t=>by
   rw[<-_S qs hinj_q b 0 (enc t)];funext q;by_cases k:∃ i:Fin m,q=qs' i
   . obtain ⟨i,rfl⟩:=k;rw[setBits_apply_eq qs' hq' 0 _ i];dsimp only[enc',qs',Function.comp_apply];rw[update_of_ne (hinj_q.ne (Fin.succ_ne_zero i)),hzero t i.succ];rfl
   . push Not at k;exact (setBits_apply_ne qs' _ _ q k).symm
  have d:runQ (U 0) (shiftQ (qs 0) 0 (eigenstate enc s))=shiftQ (qs 0) 0 (eigenstate enc s):=by rw[a 0,eigenstate,runQ_smul,runQ_sum];congr 1;exact sum_congr rfl λ t _=>by rw[runQ_smul,c 0 t,hU0 0 _ t rfl]
  have f:runQ (U 0) (shiftQ (qs 0) 1 (eigenstate enc s))=_H (((s.val*step 0:ℕ):ℝ)/r)•shiftQ (qs 0) 1 (eigenstate enc s):=by rw[a 1];exact eigenstate_perm_action hr (enc' 1) (step 0) (U 0) s λ t=>by rw[c 1 t,hU1 0 _ t rfl,<-c 1]
  have l:runQ (if isSin 0 then sinGadget (qs 0) (U 0) else cosGadget (qs 0) (U 0)) (eigenstate enc s) =
    kitaevAmp r s.val (step 0) (isSin 0) 0•eigenstate (enc' 0) s+kitaevAmp r s.val (step 0) (isSin 0) 1•eigenstate (enc' 1) s:=by
   conv_lhs=>rw[<-j,<-a 0]
   cases isSin 0
   . simp only[Bool.false_eq_true,↓reduceIte];rw[runQ_cosGadget _ _ _ _ d f,a 0,a 1];rfl
   . simp only[↓reduceIte];rw[runQ_sinGadget _ _ _ _ d f,a 0,a 1];rfl
  have g:∀ b:Fin 2,runQ ((List.ofFn λ i:Fin m=>if isSin i.succ then sinGadget (qs i.succ) (U i.succ) else cosGadget (qs i.succ) (U i.succ)).flatten) (eigenstate (enc' b) s) =
    ∑ v:Bits m,(∏ i:Fin m,kitaevAmp r s.val (step i.succ) (isSin i.succ) (v i))•eigenstate (λ t=>setBits qs (Fin.cons b v) (enc t)) s:=λ b=>by
   have h:=ih qs' hq' (enc' b) (λ t i=>by dsimp[enc',qs'];rw[update_of_ne (hinj_q.ne (Fin.succ_ne_zero i)),hzero t i.succ]) (step∘Fin.succ) (isSin∘Fin.succ) (U∘Fin.succ)
    (λ i v t hvi=>by dsimp[enc'];rw[_S qs hinj_q];exact hU0 i.succ (Fin.cons b v) t hvi)
    (λ i v t hvi=>by dsimp[enc'];rw[_S qs hinj_q,_S qs hinj_q];exact hU1 i.succ (Fin.cons b v) t hvi)
   dsimp[qs'] at h;rw[h];exact sum_congr rfl λ v _=>by congr 2;funext t;exact _S qs hinj_q b v (enc t)
  rw[l,runQ_add,runQ_smul,runQ_smul,g 0,g 1,smul_sum,smul_sum,<-sum_add_distrib,_R];exact sum_congr rfl λ v _=>by simp only[smul_smul,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
theorem kitaev_parseval_marginal {w r m:ℕ} (hr:0<r) (qs:Fin m->Fin w) (hinj_q:Injective qs) (enc:Fin r->Bits w) (hinj_e:Injective enc) (hzero:∀ t i,enc t (qs i)=0) (step:Fin m->ℕ) (isSin:Fin m->Bool) (U:Fin m->List (QGate w)) (hU0:∀ i (v:Bits m) (t:Fin r),v i=0->runQ (U i) (ket (setBits qs v (enc t)))=ket (setBits qs v (enc t))) (hU1:∀ i (v:Bits m) (t:Fin r),v i=1->runQ (U i) (ket (setBits qs v (enc t)))=ket (setBits qs v (enc ⟨(t.val+step i) % r,mod_lt _ hr⟩))) (P:Bits m->Prop) [DecidablePred P]:let G:Fin m->List (QGate w):=λ i=>if isSin i then sinGadget (qs i) (U i) else cosGadget (qs i) (U i);let ψ:=runQ ((List.ofFn G).flatten) (ket (enc ⟨0,hr⟩));∑ y:Bits w,(if P (λ i=>y (qs i)) then normSq (ψ y) else 0)=(1/(r:ℝ))*∑ s:Fin r,∑ v:Bits m,if P v then ∏ i:Fin m,kitaevProb r s.val (step i) (isSin i) (v i) else 0:=by
 intro G ψ;let b:Bits m->Fin r->ℂ:=λ v s=>(1/(sqrt r:ℂ))*∏ i:Fin m,kitaevAmp r s.val (step i) (isSin i) (v i);let E:Bits m->Fin r->Amp w:=λ v s=>eigenstate (λ t=>setBits qs v (enc t)) s;let a:Bits w->Bits m:=λ y i=>y (qs i);let kp:Fin r->Bits m->ℝ:=λ s v=>∏ i:Fin m,kitaevProb r s.val (step i) (isSin i) (v i);have hψ:ψ=∑ v:Bits m,∑ s:Fin r,b v s•E v s:=by dsimp only[ψ,G,b,E];rw[<-eigenstate_ket0_decomp hr enc,runQ_smul,runQ_sum];simp only[kitaev_multi_eigenstate hr qs hinj_q enc hzero step isSin U hU0 hU1];rw[sum_comm,smul_sum];exact sum_congr rfl λ v _=>by rw[smul_sum];exact sum_congr rfl λ s _=>(mul_smul _ _ _).symm
 have c:∀ v s y,a y≠v->E v s y=0:=λ v s y hne=>by simp only[E,eigenstate,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,ket];rw[mul_eq_zero];right;exact sum_eq_zero λ t _=>by simp[show y≠setBits qs v (enc t) from λ h=>hne (funext λ i=>by simp only[a,h,setBits_apply_eq qs hinj_q])]
 have hψ_at:∀ y,ψ y=∑ s:Fin r,b (a y) s*E (a y) s y:=λ y=>by rw[hψ];simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul];exact sum_eq_single (a y) (λ v _ l=>sum_eq_zero λ s _=>by rw[c v s y l.symm,mul_zero]) (λ h=>absurd (mem_univ _) h)
 rw[<-sum_fiberwise_of_maps_to (g:=a) (λ _ _=>mem_univ _)];have k:∀ v:Bits m,∑ y∈univ.filter (λ y=>a y=v),(if P (a y) then normSq (ψ y) else 0)=if P v then (1/(r:ℝ))*∑ s:Fin r,kp s v else 0:=λ v=>by
  by_cases d:P v
  . simp only[d,↓reduceIte];have n:∑ y∈univ.filter (λ y=>a y=v),(if P (a y) then normSq (ψ y) else 0)=∑ y:Bits w,normSq (∑ s:Fin r,b v s*E v s y):=
     (sum_congr rfl λ y hy=>by have l:a y=v:=(mem_filter.mp hy).2;simp only[l,d,↓reduceIte,hψ_at y]).trans
      (sum_subset (subset_univ _) λ y _ hy=>by rw[sum_eq_zero λ s _=>by rw[c v s y (by simpa using hy),mul_zero],map_zero])
    have f:Injective (λ t=>setBits qs v (enc t)):=λ t1 t2 h=>hinj_e (funext λ q=>by
     by_cases j:∃ i,q=qs i
     . obtain ⟨i,rfl⟩:=j;rw[hzero t1 i,hzero t2 i]
     . push Not at j;have h':setBits qs v (enc t1) q=setBits qs v (enc t2) q:=congrFun h q;rwa[setBits_apply_ne qs _ _ q j,setBits_apply_ne qs _ _ q j] at h')
    rw[n,orthonormal_normSq_sum (E v) (b v) (eigenstate_orthonormal hr _ f),mul_sum];exact sum_congr rfl λ s _=>by
     simp only[b,kp,map_mul,map_prod,Complex.normSq_div,Complex.normSq_one,Complex.normSq_ofReal,mul_self_sqrt (by positivity:(0:ℝ)<=r)]
     congr 1;exact prod_congr rfl λ i _=>normSq_kitaevAmp r s.val (step i) (isSin i) (v i)
  . simp only[d,↓reduceIte];exact sum_eq_zero λ y hy=>by simp[(mem_filter.mp hy).2,d]
 change ∑ v:Bits m,∑ y∈univ.filter (λ y=>a y=v),(if P (a y) then normSq (ψ y) else 0)=_
 rw[sum_congr rfl λ v _=>k v,sum_comm,mul_sum];exact sum_congr rfl λ v _=>by split_ifs<;>simp[kp]
def countZeros {K:ℕ} (v:Bits K):ℕ:=∑ i:Fin K,if v i=0 then 1 else 0
def bernWeight {K:ℕ} (p:ℝ) (v:Bits K):ℝ:=∏ i:Fin K,if v i=0 then p else 1-p
lemma bernWeight_nonneg {K:ℕ} {p:ℝ} (hp0:0<=p) (hp1:p<=1) (v:Bits K):0<=bernWeight p v:=prod_nonneg λ i _=>by split_ifs<;>linarith
lemma sum_bernWeight (K:ℕ) (p:ℝ):∑ v:Bits K,bernWeight p v=1:=by
 induction K with
 | zero=>simp[bernWeight]
 | succ K ih=>rw[_R];simpa only[bernWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,↓reduceIte,show (1:Fin 2)≠0 by decide,<-add_mul,add_sub_cancel,one_mul] using ih
lemma sum_bernWeight_var (K:ℕ) (p:ℝ):∑ v:Bits K,((countZeros v:ℝ)-K*p)^2*bernWeight p v=K*p*(1-p):=by
 induction K with
 | zero=>simp[countZeros,bernWeight]
 | succ K ih=>
  rw[_R]
  have a:∀ v:Bits K,(((countZeros (Fin.cons 0 v):ℝ)-((K+1:ℕ):ℝ)*p)^2*bernWeight p (Fin.cons 0 v) +
    ((countZeros (Fin.cons 1 v):ℝ)-((K+1:ℕ):ℝ)*p)^2*bernWeight p (Fin.cons 1 v)) =
    ((countZeros v:ℝ)-K*p)^2*bernWeight p v+p*(1-p)*bernWeight p v:=λ v=>by
   simp only[countZeros,bernWeight,Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,↓reduceIte,show (1:Fin 2)≠0 by decide,cast_add,cast_one,zero_add];ring
  simp only[a,sum_add_distrib,<-mul_sum,ih,sum_bernWeight];push_cast;ring
theorem chebyshev_bern {K:ℕ} {p ε:ℝ} (hK:1<=K) (hp0:0<=p) (hp1:p<=1) (hε:0<ε):∑ v:Bits K,(if ε<=|(countZeros v:ℝ)/K-p| then bernWeight p v else 0)<=1/(4*K*ε^2):=by
 have a:(0:ℝ)<K:=by positivity
 have d:((K:ℝ)*ε)^2*∑ v:Bits K,(if ε<=|(countZeros v:ℝ)/K-p| then bernWeight p v else 0)<=K/4:=by
  rw[mul_sum];have b:∑ v:Bits K,((K:ℝ)*ε)^2*(if ε<=|(countZeros v:ℝ)/K-p| then bernWeight p v else 0) ≤
    ∑ v:Bits K,((countZeros v:ℝ)-K*p)^2*bernWeight p v:=sum_le_sum λ v _=>by
   have c:=bernWeight_nonneg hp0 hp1 v;split_ifs with h
   . have b:(K:ℝ)*ε<=|(countZeros v:ℝ)-K*p|:=(by rw[show (countZeros v:ℝ)/K-p=((countZeros v:ℝ)-K*p)/K by field_simp,abs_div,abs_of_pos a,le_div_iff₀ a] at h;linarith);exact mul_le_mul_of_nonneg_right (by rw[<-sq_abs ((countZeros v:ℝ)-K*p)];exact pow_le_pow_left₀ (by positivity) b 2) c
   . rw[mul_zero];positivity
  rw[sum_bernWeight_var] at b;nlinarith [sq_nonneg (p-1/2)]
 rw[le_div_iff₀ (by positivity)];nlinarith
theorem chebyshev_bern_eighth {K:ℕ} {p:ℝ} (hK:1<=K) (hp0:0<=p) (hp1:p<=1):∑ v:Bits K,(if (1:ℝ)/8<=|(countZeros v:ℝ)/K-p| then bernWeight p v else 0)<=16/K:=by
 have h:=chebyshev_bern hK hp0 hp1 (by norm_num:(0:ℝ)<1/8);have:(K:ℝ)≠0:=by positivity
 convert h using 1;field_simp;ring
def jointBernWeight {m K:ℕ} (ps:Fin m->ℝ) (vs:Fin m->Bits K):ℝ:=∏ i:Fin m,bernWeight (ps i) (vs i)
lemma sum_jointBernWeight {m K:ℕ} (ps:Fin m->ℝ):∑ vs:Fin m->Bits K,jointBernWeight ps vs=1:=by unfold jointBernWeight;rw[<-Fintype.prod_sum];simp[sum_bernWeight]
lemma marginal_jointBernWeight {m K:ℕ} (ps:Fin m->ℝ) (i0:Fin m) (f:Bits K->ℝ):∑ vs:Fin m->Bits K,f (vs i0)*jointBernWeight ps vs=∑ v:Bits K,f v*bernWeight (ps i0) v:=by
 let g:Fin m->Bits K->ℝ:=λ i v=>if i=i0 then f v*bernWeight (ps i) v else bernWeight (ps i) v
 have a:∀ vs:Fin m->Bits K,f (vs i0)*jointBernWeight ps vs=∏ i:Fin m,g i (vs i):=λ vs=>by unfold jointBernWeight;rw[<-mul_prod_erase univ (λ i=>bernWeight (ps i) (vs i)) (mem_univ i0),<-mul_prod_erase univ (λ i=>g i (vs i)) (mem_univ i0),<-mul_assoc];exact congrArg₂ (·*·) (by simp[g]) (prod_congr rfl λ i hi=>by simp[g,(mem_erase.mp hi).1])
 simp only[a];rw[<-Fintype.prod_sum g,prod_eq_single i0]
 . simp[g]
 . intro i _ hi;simp[g,hi,sum_bernWeight]
 . simp
theorem chebyshev_union_bound {m K:ℕ} {ps:Fin m->ℝ} {ε:ℝ} (hK:1<=K) (hε:0<ε) (hp:∀ i,0<=ps i/\ps i<=1):1-(m:ℝ)/(4*K*ε^2)<=∑ vs:Fin m->Bits K,if ∀ i:Fin m,|(countZeros (vs i):ℝ)/K-ps i|<ε then jointBernWeight ps vs else 0:=by
 classical
 let df:Fin m->Bits K->ℝ:=λ i v=>|(countZeros v:ℝ)/K-ps i|;have b:∑ vs:Fin m->Bits K,(if ¬ ∀ i:Fin m,df i (vs i)<ε then jointBernWeight ps vs else 0)<=(m:ℝ)/(4*K*ε^2):=by
  have c:∑ vs:Fin m->Bits K,(if ¬ ∀ i:Fin m,df i (vs i)<ε then jointBernWeight ps vs else 0) ≤
    ∑ vs:Fin m->Bits K,∑ i:Fin m,(if ε<=df i (vs i) then (1:ℝ) else 0)*jointBernWeight ps vs:=sum_le_sum λ vs _=>by
   have d:0<=jointBernWeight ps vs:=prod_nonneg λ i _=>bernWeight_nonneg (hp i).1 (hp i).2 (vs i);split_ifs with h
   . exact sum_nonneg λ i _=>by split_ifs<;>linarith
   . obtain ⟨i0,hi₀⟩:=Classical.not_forall.mp h;have hi₀':ε<=df i0 (vs i0):=le_of_not_gt hi₀;exact le_trans (by simp[hi₀']) (single_le_sum (f:=λ i=>(if ε<=df i (vs i) then (1:ℝ) else 0)*jointBernWeight ps vs) (λ i _=>by split_ifs<;>linarith) (mem_univ i0))
  calc ∑ vs:Fin m->Bits K,_<=_:=c
   _=∑ i:Fin m,∑ vs:Fin m->Bits K,(if ε<=df i (vs i) then (1:ℝ) else 0)*jointBernWeight ps vs:=sum_comm
   _=∑ i:Fin m,∑ v:Bits K,(if ε<=df i v then bernWeight (ps i) v else 0):=sum_congr rfl λ i _=>by rw[marginal_jointBernWeight ps i (λ v=>if ε<=df i v then 1 else 0)];exact sum_congr rfl λ v _=>by split_ifs<;>simp
   _<=∑ _i:Fin m,1/(4*K*ε^2):=sum_le_sum λ i _=>chebyshev_bern hK (hp i).1 (hp i).2 hε
   _=(m:ℝ)/(4*K*ε^2):=by simp[div_eq_mul_inv]
 have a:(∑ vs:Fin m->Bits K,if ∀ i:Fin m,df i (vs i)<ε then jointBernWeight ps vs else 0) +
   (∑ vs:Fin m->Bits K,if ¬ ∀ i:Fin m,df i (vs i)<ε then jointBernWeight ps vs else 0)=1:=by
  rw[<-sum_add_distrib,<-sum_jointBernWeight ps];exact sum_congr rfl λ vs _=>by split_ifs<;>simp
 linarith
theorem kitaev_chebyshev_seven_eighths {L:ℕ} (hL:1<=L) (ps:Fin (2*L)->ℝ) (hp:∀ i,0<=ps i/\ps i<=1):(7:ℝ)/8<=∑ vs:Fin (2*L)->Bits (1024*L),if ∀ i:Fin (2*L),|(2*(countZeros (vs i):ℝ)/((1024*L:ℕ):ℝ)-1)-(2*ps i-1)|<1/8 then jointBernWeight ps vs else 0:=by
 have h:=chebyshev_union_bound (m:=2*L) (K:=1024*L) (ps:=ps) (ε:=1/16) (by omega) (by norm_num) hp;rw[show 1-((2*L:ℕ):ℝ)/(4*((1024*L:ℕ):ℝ)*((1:ℝ)/16)^2)=7/8 by have:(L:ℝ)≠0:=(by positivity);push_cast;field_simp;ring] at h;refine le_trans h (le_of_eq (sum_congr rfl λ vs _=>?_));have a:(∀ i:Fin (2*L),|(countZeros (vs i):ℝ)/((1024*L:ℕ):ℝ)-ps i|<1/16) ↔
   (∀ i:Fin (2*L),|(2*(countZeros (vs i):ℝ)/((1024*L:ℕ):ℝ)-1)-(2*ps i-1)|<1/8):=
  forall_congr' λ i=>by
   rw[show (2*(countZeros (vs i):ℝ)/((1024*L:ℕ):ℝ)-1)-(2*ps i-1)=2*((countZeros (vs i):ℝ)/((1024*L:ℕ):ℝ)-ps i) by ring,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
   constructor<;>intro h'<;>linarith
 simp only[a]
end KitaevQuantum
noncomputable def distT (x y:ℝ):ℝ:=|x-y-(⌊x-y+1/2⌋:ℝ)|
lemma distT_nonneg (x y:ℝ):0<=distT x y:=abs_nonneg _
lemma distT_le_half (x y:ℝ):distT x y<=1/2:=by unfold distT;have:=Int.floor_le (x-y+1/2);have:=Int.lt_floor_add_one (x-y+1/2);rw[abs_le];constructor<;>linarith
lemma distT_le_abs_sub_int (x y:ℝ) (k:ℤ):distT x y<=|x-y-(k:ℝ)|:=by
 set m:=⌊x-y+1/2⌋;have a:=Int.floor_le (x-y+1/2);have b:=Int.lt_floor_add_one (x-y+1/2);rcases lt_trichotomy k m with hlt | rfl | hgt
 . have:(k:ℝ)+1<=m:=(by exact_mod_cast Int.add_one_le_iff.mpr hlt);exact le_trans (distT_le_half x y) (by rw[abs_of_nonneg (by linarith)];linarith)
 . exact le_rfl
 . have:(m:ℝ)+1<=k:=(by exact_mod_cast Int.add_one_le_iff.mpr hgt);exact le_trans (distT_le_half x y) (by rw[abs_of_neg (by linarith)];linarith)
lemma distT_symm (x y:ℝ):distT x y=distT y x:=by
 have c:∀ a b,distT a b<=distT b a:=λ a b=>by
  have h:=distT_le_abs_sub_int a b (-⌊b-a+1/2⌋);push_cast at h
  calc distT a b<=|-(b-a-(⌊b-a+1/2⌋:ℝ))|:=by convert h using 2;ring
   _=distT b a:=abs_neg _
 exact le_antisymm (c x y) (c y x)
lemma distT_triangle (x y z:ℝ):distT x z<=distT x y+distT y z:=by
 have h:=distT_le_abs_sub_int x z (⌊x-y+1/2⌋+⌊y-z+1/2⌋);push_cast at h
 calc distT x z<=|(x-y-(⌊x-y+1/2⌋:ℝ))+(y-z-(⌊y-z+1/2⌋:ℝ))|:=by convert h using 2;ring
  _<=distT x y+distT y z:=abs_add_le _ _
lemma distT_add_int_right (x y:ℝ) (k:ℤ):distT x (y+(k:ℝ))=distT x y:=by
 apply le_antisymm
 . have h:=distT_le_abs_sub_int x (y+k) (⌊x-y+1/2⌋-k);push_cast at h;exact le_trans h (by unfold distT;apply le_of_eq;congr 1;ring)
 . have h:=distT_le_abs_sub_int x y (⌊x-(y+k)+1/2⌋+k);push_cast at h;exact le_trans h (by unfold distT;apply le_of_eq;congr 1;ring)
lemma distT_double_exists_bit {t z δ:ℝ} (h:distT (2*t) z<δ):∃ b:Bool,distT t (z/2+(if b then (1:ℝ)/2 else 0))<δ/2:=by
 set k:=⌊2*t-z+1/2⌋;have a:|2*t-z-k|<δ:=h;set q:=k/2;set r:=k % 2;have c:(k:ℝ)=2*q+r:=by exact_mod_cast (by omega:k=2*q+r)
 rcases Int.emod_two_eq_zero_or_one k with hr | hr
 . refine ⟨false,lt_of_le_of_lt (distT_le_abs_sub_int t (z/2+0) q) ?_⟩
   have:(r:ℝ)=0:=(by exact_mod_cast hr);rw[show t-(z/2+0)-q=(2*t-z-k)/2 by linarith,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)];linarith
 . refine ⟨true,lt_of_le_of_lt (distT_le_abs_sub_int t (z/2+1/2) q) ?_⟩
   have:(r:ℝ)=1:=(by exact_mod_cast hr);rw[show t-(z/2+1/2)-q=(2*t-z-k)/2 by linarith,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)];linarith
def quadrantBits (C S K:ℕ):Bool×Bool:=
 let cPos:=decide (K<=2*C);let sPos:=decide (K<=2*S);let absC:=if cPos then 2*C-K else K-2*C;let absS:=if sPos then 2*S-K else K-2*S
 let cDom:=decide (absS<=absC);((cDom && !cPos) || (!cDom && !sPos),!cDom)
def quadrantVal (hi lo:Bool):ℕ:=(if hi then 2 else 0)+(if lo then 1 else 0)
private lemma _U {u x' y':ℝ} (hx:|x'-cos (2*pi*u)|<1/8) (hy:|y'-sin (2*pi*u)|<1/8) (p:|y'|<=x'):distT u 0<1/6:=by
 set k:=⌊u+1/2⌋;set v:=u-k;set w:=|v|;have g:=pi_pos;have h:w<=1/2:=abs_le.mpr ⟨by linarith [Int.floor_le (u+1/2)],by linarith [Int.lt_floor_add_one (u+1/2)]⟩;rw[show distT u 0=w by simp[distT,w,v,k]];have b:2*pi*u=2*pi*v+k*(2*pi):=by dsimp[v];ring
 rw[b,Real.cos_add_int_mul_two_pi] at hx;rw[b,Real.sin_add_int_mul_two_pi] at hy;have c:cos (2*pi*w)=cos (2*pi*v):=by rcases le_total 0 v with h0 | h0<;>simp[w,abs_of_nonneg,abs_of_nonpos,h0,mul_neg,Real.cos_neg]
 have d:sin (2*pi*w)=|sin (2*pi*v)|:=by
  have a:0<=sin (2*pi*w):=Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith);rcases le_total 0 v with h0 | h0
  . rw[show w=v from abs_of_nonneg h0] at a ⊢;exact (abs_of_nonneg a).symm
  . rw[show w=-v from abs_of_nonpos h0,mul_neg,Real.sin_neg] at a ⊢;rw[abs_of_nonpos (by linarith)]
 have j:-1/8<cos (2*pi*w):=by rw[c];linarith [(abs_lt.mp hx).2,abs_nonneg y']
 have l:sin (2*pi*w)-1/4<cos (2*pi*w):=by rw[c,d];have:|sin (2*pi*v)|-|y'|<=|y'-sin (2*pi*v)|:=(by rw[abs_sub_comm];exact abs_sub_abs_le_abs_sub _ _);linarith [(abs_lt.mp hx).2]
 by_contra hge;push Not at hge
 by_cases m:w<=1/3
 . have f:cos (2*pi*w)<=1/2:=Real.cos_pi_div_three▸strictAntiOn_cos.antitoneOn ⟨by nlinarith,by nlinarith⟩ ⟨by nlinarith,by nlinarith⟩ (by nlinarith);have n:sqrt 3/2<=sin (2*pi*w):=by
    rw[<-Real.sin_pi_div_three];by_cases o:w<=1/4
    . exact Real.strictMonoOn_sin.monotoneOn ⟨by nlinarith,by nlinarith⟩ ⟨by nlinarith,by nlinarith⟩ (by nlinarith)
    . rw[<-Real.sin_pi_sub (2*pi*w)];exact Real.strictMonoOn_sin.monotoneOn ⟨by nlinarith,by nlinarith⟩ ⟨by nlinarith,by nlinarith⟩ (by nlinarith)
   have:((5:ℝ)/3)^2<(sqrt 3)^2:=(by rw[sq_sqrt (by norm_num)];norm_num);nlinarith [Real.sqrt_nonneg 3]
 . have f:cos (2*pi*w)<=-1/2:=by
    rw[show (-1/2:ℝ)=cos (2*pi/3) by rw[show 2*pi/3=pi-pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three];ring];exact strictAntiOn_cos.antitoneOn ⟨by nlinarith,by nlinarith⟩ ⟨by nlinarith,by nlinarith⟩ (by nlinarith)
   linarith
private lemma _V {X K:ℕ} (hK:1<=K):((if decide (K<=2*X) then 2*X-K else K-2*X:ℕ):ℝ)=K*|2*(X:ℝ)/K-1|:=by
 have a:(0:ℝ)<K:=by positivity
 by_cases h:K<=2*X
 . have b:0<=2*(X:ℝ)/K-1:=(by rw[sub_nonneg,one_le_div a];exact_mod_cast h);simp only[decide_eq_true h,↓reduceIte,abs_of_nonneg b,cast_sub h];push_cast;field_simp
 . have c:2*(X:ℝ)/K-1<=0:=(by rw[sub_nonpos,div_le_one a];exact_mod_cast le_of_not_ge h);simp only[decide_eq_false h,Bool.false_eq_true,↓reduceIte,abs_of_nonpos c,cast_sub (le_of_not_ge h)];push_cast;field_simp;ring
theorem quadrant_distT_lt_sixth {C S K:ℕ} {t:ℝ} (hK:1<=K) (hc:|(2*(C:ℝ)/K-1)-cos (2*pi*t)|<1/8) (hs:|(2*(S:ℝ)/K-1)-sin (2*pi*t)|<1/8):let q:=quadrantBits C S K;distT t ((quadrantVal q.1 q.2:ℝ)/4)<1/6:=by
 have k:(0:ℝ)<K:=by positivity
 set cx:=2*(C:ℝ)/K-1;set sy:=2*(S:ℝ)/K-1;set c:=decide (K<=2*C);set d:=decide (K<=2*S);set n:=if c then 2*C-K else K-2*C;set o:=if d then 2*S-K else K-2*S
 set f:=decide (o<=n);have l:(n:ℝ)=K*|cx|:=_V hK;have m:(o:ℝ)=K*|sy|:=_V hK;have b:∀ X:ℕ,(decide (K<=2*X)=true->0<=2*(X:ℝ)/K-1)/\(decide (K<=2*X)=false->2*(X:ℝ)/K-1<=0):=λ X=>
  ⟨λ h=>by rw[sub_nonneg,one_le_div k];exact_mod_cast of_decide_eq_true h,λ h=>by rw[sub_nonpos,div_le_one k];exact_mod_cast le_of_not_ge (of_decide_eq_false h)⟩
 have g:∀ u v:ℝ,|-u - -v|=|u-v|:=λ u v=>by rw[<-abs_neg (u-v)];congr 1;ring
 have p:∀ {a x' y':ℝ},|x'-cos (2*pi*(t-a))|<1/8->|y'-sin (2*pi*(t-a))|<1/8->|y'|<=x'->distT t a<1/6:=λ {a _ _} h1 h2 h3=>by rw[show distT t a=distT (t-a) 0 by simp[distT]];exact _U h1 h2 h3
 dsimp only;rw[show quadrantBits C S K=((f && !c) || (!f && !d),!f) from rfl];cases hcD:f
 . have j:|cx|<=|sy|:=le_of_mul_le_mul_left (by rw[<-m,<-l];exact_mod_cast le_of_not_ge (of_decide_eq_false hcD)) k;cases hsP:d
   . rw[show (quadrantVal ((false && !c) || (!false && !false)) (!false):ℝ)/4=3/4 by norm_num [quadrantVal]];refine p (x':=-sy) (y':=cx) ?_ ?_ (by rwa[abs_of_nonpos ((b S).2 hsP)] at j)
     . rw[show 2*pi*(t-3/4)=2*pi*t-pi/2-pi by ring,Real.cos_sub_pi,Real.cos_sub_pi_div_two,g];exact hs
     . rw[show 2*pi*(t-3/4)=2*pi*t-pi/2-pi by ring,Real.sin_sub_pi,Real.sin_sub_pi_div_two,neg_neg];exact hc
   . rw[show (quadrantVal ((false && !c) || (!false && !true)) (!false):ℝ)/4=1/4 by norm_num [quadrantVal]];refine p (x':=sy) (y':=-cx) ?_ ?_ (by rw[abs_neg];rwa[abs_of_nonneg ((b S).1 hsP)] at j)
     . rw[show 2*pi*(t-1/4)=2*pi*t-pi/2 by ring,Real.cos_sub_pi_div_two];exact hs
     . rw[show 2*pi*(t-1/4)=2*pi*t-pi/2 by ring,Real.sin_sub_pi_div_two,g];exact hc
 . have j:|sy|<=|cx|:=le_of_mul_le_mul_left (by rw[<-m,<-l];exact_mod_cast of_decide_eq_true hcD) k;cases hcP:c
   . rw[show (quadrantVal ((true && !false) || (!true && !d)) (!true):ℝ)/4=1/2 by norm_num [quadrantVal]];refine p (x':=-cx) (y':=-sy) ?_ ?_ (by rw[abs_neg];rwa[abs_of_nonpos ((b C).2 hcP)] at j)
     . rw[show 2*pi*(t-1/2)=2*pi*t-pi by ring,Real.cos_sub_pi,g];exact hc
     . rw[show 2*pi*(t-1/2)=2*pi*t-pi by ring,Real.sin_sub_pi,g];exact hs
   . rw[show (quadrantVal ((true && !true) || (!true && !d)) (!true):ℝ)/4=0 by norm_num [quadrantVal]];exact _U hc hs (by rwa[abs_of_nonneg ((b C).1 hcP)] at j)
def kitaevDecodeBit (hi lo bPrev:Bool):Bool:=xor hi (!lo && bPrev)
def kitaevDecodeAux:List (Bool×Bool)->Bool×ℕ×ℕ
 | []=>(false,0,0)
 | [(hi,lo)]=>(hi,quadrantVal hi lo,2)
 | (hi,lo) :: rest=>let r:=kitaevDecodeAux rest;let b:=kitaevDecodeBit hi lo r.1;(b,(if b then 2^r.2.2 else 0)+r.2.1,r.2.2+1)
def kitaevDecode (L:ℕ) (C S:Fin L->ℕ) (K:ℕ):ℕ:=(kitaevDecodeAux (List.ofFn λ j:Fin L=>quadrantBits (C j) (S j) K)).2.1
private lemma _W {x:ℝ} (h:(1/4<=x/\x<=3/4)\/(-3/4<=x/\x<=-1/4)):1/4<=distT x 0:=by
 have a:∀ y:ℝ,1/4<=y->y<=3/4->1/4<=distT y 0:=λ y h1 h2=>by
  unfold distT;set k:=⌊y+1/2⌋;have:=Int.floor_le (y+1/2);have:=Int.lt_floor_add_one (y+1/2);have d:0<=k:=Int.floor_nonneg.mpr (by linarith);have c:k<2:=(by exact_mod_cast (by linarith:(k:ℝ)<2));have b:k=0\/k=1:=(by omega);rcases b with b | b
  . rw[show ⌊y-0+1/2⌋=0 by rw[sub_zero];exact b];simp[abs_of_nonneg (by linarith:0<=y)];linarith
  . rw[show ⌊y-0+1/2⌋=1 by rw[sub_zero];exact b];simp[abs_of_nonpos (by linarith:y-1<=0)];linarith
 rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
 . exact a x h1 h2
 . rw[show distT x 0=distT (x+1) 0 by rw[distT_symm x 0,distT_symm (x+1) 0,show x+1=x+((1:ℤ):ℝ) by norm_num,distT_add_int_right]];exact a (x+1) (by linarith) (by linarith)
private lemma _X (hi lo d:Bool) {u:ℝ} (hu0:0<=u) (hu1:u<1/2) (hb:d=true↔1/4<=u):1/4<=distT (u+(if !(kitaevDecodeBit hi lo d) then (1:ℝ)/2 else 0)) ((quadrantVal hi lo:ℝ)/4):=by
 rw[show ∀ a b:ℝ,distT a b=distT (a-b) 0 from λ a b=>by simp[distT]];have c:d=false->u<1/4:=λ h=>by by_contra hle;exact absurd (hb.mpr (le_of_not_gt hle)) (by simp[h])
 cases hi<;>cases lo<;>cases d<;>apply _W <;>
  (try have:=c rfl)<;>(try have:=hb.mp rfl) <;>
  norm_num [kitaevDecodeBit,quadrantVal]<;>first | (left;constructor<;>linarith) | (right;constructor<;>linarith)
theorem kitaevDecodeAux_spec (al:List (Bool×Bool)) (hne:al≠[]):∀ φ:ℝ,(∀ (k:ℕ) (hk:k<al.length),distT ((2^k:ℝ)*φ) ((quadrantVal al[k].1 al[k].2:ℝ)/4)<1/6)->let res:=kitaevDecodeAux al;res.2.2=al.length+1/\res.2.1<2^res.2.2/\(res.1=true↔2^(res.2.2-1)<=res.2.1)/\distT φ ((res.2.1:ℝ)/(2^res.2.2:ℝ))<1/(3*(2^al.length:ℝ)):=by
 induction al with
 | nil=>exact absurd rfl hne
 | cons a rest ih=>
  intro φ hall;rcases a with ⟨hi,lo⟩;cases rest with
  | nil=>
   have d:=hall 0 (by simp);simp only[pow_zero,one_mul,List.getElem_cons_zero] at d;simp only[kitaevDecodeAux,List.length_singleton,pow_one];exact ⟨trivial,by cases hi<;>cases lo<;>decide,by cases hi<;>cases lo<;>decide,by norm_num at d ⊢;exact d⟩
  | cons a2 rest'=>
   obtain ⟨g,o,p,q⟩:=ih (by simp) (2*φ) λ k hk=>by have h:=hall (k+1) (Nat.succ_lt_succ hk);simp only[List.getElem_cons_succ,pow_succ] at h;convert h using 2;ring
   set r:=kitaevDecodeAux (a2 :: rest');set b:=kitaevDecodeBit hi lo r.1;have s:kitaevDecodeAux ((hi,lo) :: a2 :: rest')=(b,(if b then 2^r.2.2 else 0)+r.2.1,r.2.2+1):=rfl
   rw[s];refine ⟨by simp[g],by rw[pow_succ];cases b<;>simp<;>omega,by simp only[Nat.add_sub_cancel];cases b<;>simp;omega,?_⟩;have j:(0:ℝ)<(2^r.2.2:ℝ):=(by positivity);set c:=(r.2.1:ℝ)/(2^r.2.2:ℝ);obtain ⟨bS,m⟩:=distT_double_exists_bit q;rw[show 1/(3*(2^(a2 :: rest').length:ℝ))/2=1/(3*(2^((hi,lo) :: a2 :: rest').length:ℝ)) by simp only[length_cons,pow_succ];ring] at m;have w:1/(3*(2^((hi,lo) :: a2 :: rest').length:ℝ))<=1/12:=(by have:(4:ℝ)<=(2^((hi,lo) :: a2 :: rest').length:ℝ):=(by exact_mod_cast pow_le_pow_right (by decide:0<2) (by simp:2<=((hi,lo) :: a2 :: rest').length));rw[div_le_div_iff₀ (by positivity) (by norm_num)];linarith);have d:=hall 0 (by simp);simp only[pow_zero,one_mul,List.getElem_cons_zero] at d;have l:distT (c/2+(if bS then (1:ℝ)/2 else 0)) ((quadrantVal hi lo:ℝ)/4)<1/4:=(by have:=distT_triangle (c/2+(if bS then (1:ℝ)/2 else 0)) φ ((quadrantVal hi lo:ℝ)/4);rw[distT_symm _ φ] at this;linarith);have t:c/2<1/2:=(by have:c<1:=(by dsimp[c];rw[div_lt_one j];exact_mod_cast o);linarith);have u:r.1=true↔1/4<=c/2:=by
    rw[p];dsimp[c];have v:(2^r.2.2:ℝ)=2*(2^(r.2.2-1):ℝ):=by exact_mod_cast (by conv_lhs=>rw[<-sub_add_cancel (by omega:1<=r.2.2)];rw[pow_succ']:2^r.2.2=2*2^(r.2.2-1))
    rw[le_div_iff₀ (by norm_num:(0:ℝ)<2),le_div_iff₀ j,v];exact ⟨λ h=>by linarith [show (2^(r.2.2-1):ℝ)<=r.2.1 by exact_mod_cast h],λ h=>by exact_mod_cast (by linarith:(2^(r.2.2-1):ℝ)<=r.2.1)⟩
   have f:bS=b:=(by by_contra hne_b;have n:bS=!b:=(by cases h1:bS<;>cases h2:b<;>simp_all);rw[n] at l;exact not_lt_of_ge (_X hi lo r.1 (by positivity) t u) l);rw[f] at m;rwa[show ((((if b then 2^r.2.2 else 0)+r.2.1:ℕ):ℝ)/(2^(r.2.2+1):ℝ))=c/2+(if b then (1:ℝ)/2 else 0) by dsimp[c];rw[pow_succ];cases b<;>simp<;>field_simp;ring]
theorem kitaevDecode_distT_lt {L K:ℕ} {C S:Fin L->ℕ} {φ:ℝ} (hL:1<=L) (hK:1<=K) (hc:∀ j:Fin L,|(2*(C j:ℝ)/K-1)-cos (2*pi*((2^j.val:ℝ)*φ))|<1/8) (hs:∀ j:Fin L,|(2*(S j:ℝ)/K-1)-sin (2*pi*((2^j.val:ℝ)*φ))|<1/8):kitaevDecode L C S K<2^(L+1)/\distT φ ((kitaevDecode L C S K:ℝ)/(2^(L+1):ℝ))<1/(3*(2^L:ℝ)):=by
 let al:=List.ofFn λ j:Fin L=>quadrantBits (C j) (S j) K;have g:al≠[]:=λ h=>by have:=congrArg List.length h;simp[al] at this;omega
 obtain ⟨c,d,_,a⟩:=kitaevDecodeAux_spec al g φ λ k hk=>by have b:k<L:=(by simpa[al] using hk);rw[show al[k]=quadrantBits (C ⟨k,b⟩) (S ⟨k,b⟩) K by simp[al]];exact quadrant_distT_lt_sixth hK (hc ⟨k,b⟩) (hs ⟨k,b⟩)
 have f:al.length=L:=by simp[al]
 rw[f] at c a;rw[c] at d a;exact ⟨d,a⟩
theorem kitaevDecode_real_approx {n K s r:ℕ} {C S:Fin (2*n+2)->ℕ} (hK:1<=K) (hs1:1<=s) (hsr:s<r) (hrn:r<2^n) (hc:∀ j:Fin (2*n+2),|(2*(C j:ℝ)/K-1)-cos (2*pi*((2^j.val:ℝ)*((s:ℝ)/r)))|<1/8) (hs:∀ j:Fin (2*n+2),|(2*(S j:ℝ)/K-1)-sin (2*pi*((2^j.val:ℝ)*((s:ℝ)/r)))|<1/8):let L:=2*n+2;let y:=kitaevDecode L C S K;y<2^(L+1)/\|((y:ℝ)/(2^(L+1):ℝ))-(s:ℝ)/r|<1/(2*(r:ℝ)^2):=by
 dsimp only;let L:=2*n+2;obtain ⟨c,d⟩:=kitaevDecode_distT_lt (L:=L) (C:=C) (S:=S) (by omega) hK hc hs;set y:=kitaevDecode L C S K;set φ:=(s:ℝ)/r;set z:=(y:ℝ)/(2^(L+1):ℝ);have b:(0:ℝ)<r:=by exact_mod_cast (by omega:0<r)
 have h:(0:ℝ)<1/(r:ℝ):=by positivity
 have f:2*(r:ℝ)^2<3*(2^L:ℝ):=by
  have t:r^2<2^(2*n):=by have:=Nat.mul_lt_mul_of_lt_of_lt hrn hrn;rwa[<-sq,<-pow_add,<-two_mul] at this
  have:2^L=4*2^(2*n):=by dsimp[L];ring
  exact_mod_cast (by omega:2*r^2<3*2^L)
 set k:=⌊φ-z+1/2⌋;have a:|φ-z-k|<1/(2*(r:ℝ)^2):=lt_trans d (one_div_lt_one_div_of_lt (by positivity) f);have l:1/(2*(r:ℝ)^2)<1/(r:ℝ):=one_div_lt_one_div_of_lt b (by nlinarith [show (2:ℝ)<=r by exact_mod_cast (by omega:2<=r)]);have m:1/(r:ℝ)<=φ:=div_le_div_of_nonneg_right (by exact_mod_cast hs1) b.le;have o:φ<=1-1/(r:ℝ):=by rw[show 1-1/(r:ℝ)=((r:ℝ)-1)/r by field_simp];exact div_le_div_of_nonneg_right (by linarith [show (s:ℝ)+1<=r by exact_mod_cast hsr]) b.le
 have p:0<=z:=(by positivity);have q:z<1:=by dsimp[z];rw[div_lt_one (by positivity)];exact_mod_cast c
 have g:k=0:=by
  by_contra hne;rcases lt_or_gt_of_ne hne with hlt | hgt
  . have:(k:ℝ)<=-1:=(by exact_mod_cast Int.le_sub_one_of_lt hlt);rw[abs_of_pos (by linarith)] at a;linarith
  . have:(1:ℝ)<=k:=(by exact_mod_cast hgt);rw[abs_of_nonpos (by linarith)] at a;linarith
 rw[g,Int.cast_zero,sub_zero,abs_sub_comm] at a;exact ⟨c,a⟩
theorem p_split_arith_ge (n:ℕ):1/(8*((n:ℝ)+1))<=(1/6:ℝ)*((1/((n:ℝ)+1))*(7/8)):=by
 have:(0:ℝ)<(n:ℝ)+1:=by positivity
 rw[div_le_iff₀ (by positivity),show (1/6:ℝ)*((1/((n:ℝ)+1))*(7/8))*(8*((n:ℝ)+1))=7/6 by field_simp];norm_num
noncomputable def kitaevPs (r L s:ℕ) (i:Fin (2*L)):ℝ:=if i.val<L then (1+cos (2*pi*((s*2^i.val:ℕ):ℝ)/r))/2 else (1+sin (2*pi*((s*2^(i.val-L):ℕ):ℝ)/r))/2
def kitaevDec (L K:ℕ) (vs:Fin (2*L)->Bits K):ℕ:=
 kitaevDecode L (λ j=>countZeros (vs ⟨j.val,by omega⟩)) (λ j=>countZeros (vs ⟨L+j.val,by omega⟩)) K
theorem kitaev_good_eigen_prob {n X a r:ℕ} (hXlt:X<2^n) (hX3:3<=X) (hcop:Nat.gcd a X=1) (hr1:1<=r) (hrX:r<X) (hrev:r % 2=0) (hpow:a^r % X=1) (hne1:a^(r/2) % X≠1) (hnen1:a^(r/2) % X≠X-1):let L:=2*n+2;let K:=1024*L;let W:=2*n+16;(7:ℝ)/(8*((n:ℝ)+1))<=(1/(r:ℝ))*∑ s:Fin r,∑ vs:Fin (2*L)->Bits K,if (let g:=cfExtractFn (2*W) (kitaevDec L K vs) (2^(L+1)) a X;1<g/\g<X/\g∣X) then jointBernWeight (kitaevPs r L s.val) vs else 0:=by
 dsimp only;let L:=2*n+2;let K:=1024*L;let W:=2*n+16;let P (vs:Fin (2*L)->Bits K):=let g:=cfExtractFn (2*W) (kitaevDec L K vs) (2^(L+1)) a X;1<g/\g<X/\g∣X;have d:∀ s i,0<=kitaevPs r L s i/\kitaevPs r L s i<=1:=λ s i=>by
  unfold kitaevPs;split_ifs
  . constructor<;>linarith [Real.neg_one_le_cos (2*pi*((s*2^i.val:ℕ):ℝ)/r),Real.cos_le_one (2*pi*((s*2^i.val:ℕ):ℝ)/r)]
  . constructor<;>linarith [Real.neg_one_le_sin (2*pi*((s*2^(i.val-L):ℕ):ℝ)/r),Real.sin_le_one (2*pi*((s*2^(i.val-L):ℕ):ℝ)/r)]
 have l:∀ s:Fin r,(if s.val.gcd r=1 then (7:ℝ)/8 else 0)<=∑ vs:Fin (2*L)->Bits K,if P vs then jointBernWeight (kitaevPs r L s.val) vs else 0:=λ s=>by
  let b:=kitaevPs r L s.val;have o:∀ vs:Fin (2*L)->Bits K,0<=jointBernWeight b vs:=λ vs=>prod_nonneg λ i _=>bernWeight_nonneg (d s.val i).1 (d s.val i).2 (vs i);by_cases c:s.val.gcd r=1
  . simp only[c,↓reduceIte];have p:1<=s.val:=(by by_contra h0;rw[show s.val=0 by omega,Nat.gcd_zero_left] at c;omega);refine le_trans (kitaev_chebyshev_seven_eighths (L:=L) (by omega) b (d s.val)) (sum_le_sum λ vs _=>?_);split_ifs with hgood hfac
    . exact le_rfl
    . exfalso;apply hfac
      let φ:=(s.val:ℝ)/r;have f:∀ j:Fin L,2*pi*((s.val*2^j.val:ℕ):ℝ)/r=2*pi*((2^j.val:ℝ)*φ):=λ j=>by dsimp[φ];push_cast;ring
      have v:∀ j:Fin L,|(2*(countZeros (vs ⟨j.val,by omega⟩):ℝ)/K-1)-cos (2*pi*((2^j.val:ℝ)*φ))|<1/8:=λ j=>by have k:2*b ⟨j.val,by omega⟩-1=cos (2*pi*((2^j.val:ℝ)*φ)):=(by simp only[b,kitaevPs,j.isLt,↓reduceIte,f j];ring);simpa only[k] using hgood ⟨j.val,by omega⟩
      have w:∀ j:Fin L,|(2*(countZeros (vs ⟨L+j.val,by omega⟩):ℝ)/K-1)-sin (2*pi*((2^j.val:ℝ)*φ))|<1/8:=λ j=>by have k:2*b ⟨L+j.val,by omega⟩-1=sin (2*pi*((2^j.val:ℝ)*φ)):=(by simp only[b,kitaevPs,show ¬ L+j.val<L by omega,↓reduceIte,Nat.add_sub_cancel_left,f j];ring);simpa only[k] using hgood ⟨L+j.val,by omega⟩
      have q:|(kitaevDec L K vs:ℝ)/((2^(L+1):ℕ):ℝ)-φ|<1/(2*(r:ℝ)^2):=(by simpa only[kitaevDec,L,cast_pow,Nat.cast_ofNat] using (kitaevDecode_real_approx (n:=n) (K:=K) (by omega) p s.isLt (lt_trans hrX hXlt) v w).2);exact cfExtractFn_finds_factor W (kitaevDec L K vs) (2^(L+1)) a X s.val r (by omega) (Nat.one_le_pow _ _ (by decide)) (Nat.pow_lt_pow_right (by decide) (by omega)) hX3 hcop hr1 hrX hrev hpow hne1 hnen1 c q
    . exact o vs
    . exact le_rfl
  . simp only[c,↓reduceIte];exact sum_nonneg λ vs _=>by split_ifs<;>[exact o vs;exact le_rfl]
 have m:((univ.filter λ s:Fin r=>s.val.gcd r=1).card:ℝ)=totient r:=by rw[<-card_coprime_range_eq_totient r];congr 1;exact card_bij (λ s _=>s.val) (λ s h=>mem_filter.mpr ⟨mem_range.mpr s.isLt,(mem_filter.mp h).2⟩) (λ _ _ _ _ h=>Fin.ext h) (λ s h=>⟨⟨s,(mem_range.mp (mem_filter.mp h).1)⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩)
 have t:(totient r:ℝ)*(7/8)<=∑ s:Fin r,(if s.val.gcd r=1 then (7:ℝ)/8 else 0):=by rw[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,m]
 have u:(0:ℝ)<r:=by positivity
 have x:(7:ℝ)/(8*((n:ℝ)+1))<=(1/(r:ℝ))*((totient r:ℝ)*(7/8)):=by
  rw[div_le_iff₀ (by positivity),show (1/(r:ℝ))*((totient r:ℝ)*(7/8))*(8*((n:ℝ)+1))=7*(((totient r:ℝ)*((n:ℝ)+1))/r) by field_simp]
  have:(1:ℝ)<=((totient r:ℝ)*((n:ℝ)+1))/r:=(by rw[one_le_div u];exact totient_lower_bound_lt_pow r n hr1 (lt_trans hrX hXlt));linarith
 exact le_trans x (mul_le_mul_of_nonneg_left (le_trans t (sum_le_sum λ s _=>l s)) (by positivity))
theorem kitaev_trial_success_ge {n X A B:ℕ} (hXlt:X<2^n) (hXodd:X % 2=1) (hA:1<A) (hB:1<B) (hAB_cop:Nat.gcd A B=1) (hAB_eq:A*B=X) (succProb:ℕ->ℝ) (hnn:∀ a,0<=succProb a) (hdir:∀ a,1<Nat.gcd a X/\Nat.gcd a X<X->1<=succProb a) (hgood:∀ a,HasGoodOrder X a->(7:ℝ)/(8*((n:ℝ)+1))<=succProb a):1/(8*((n:ℝ)+1))<=(1/(2^(n+1):ℝ))*∑ a∈range (2^(n+1)),succProb (a % X):=by
 have c:(7:ℝ)/(8*((n:ℝ)+1))<=1:=by rw[div_le_one (by positivity)];linarith [show (0:ℝ)<=n by positivity]
 have b:∀ a∈range (2^(n+1)),(if IsWinBase X (a % X) then (7:ℝ)/(8*((n:ℝ)+1)) else 0)<=succProb (a % X):=λ a _=>by
  split_ifs with hw
  . rcases hw with hd | hg
    . exact le_trans c (hdir _ hd)
    . exact hgood _ hg
  . exact hnn _
 calc 1/(8*((n:ℝ)+1))<=(1/6:ℝ)*((1/((n:ℝ)+1))*(7/8)):=p_split_arith_ge n
  _=(1/6:ℝ)*((7:ℝ)/(8*((n:ℝ)+1))):=by have:(0:ℝ)<(n:ℝ)+1:=(by positivity);field_simp
  _<=(((filter (λ a=>IsWinBase X (a % X)) (range (2^(n+1)))).card:ℝ)/(2^(n+1):ℝ))*((7:ℝ)/(8*((n:ℝ)+1))):=mul_le_mul_of_nonneg_right (mod_uniform_win_base_real n X A B hXlt hXodd hA hB hAB_cop hAB_eq) (by positivity)
  _=(1/(2^(n+1):ℝ))*∑ a∈range (2^(n+1)),if IsWinBase X (a % X) then (7:ℝ)/(8*((n:ℝ)+1)) else 0:=by rw[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul];ring
  _<=_:=mul_le_mul_of_nonneg_left (sum_le_sum b) (by positivity)
theorem bernoulli_inv_le (p:ℝ) (R:ℕ) (_hp0:0<=p) (hp1:p<=1):(1-p)^R*(1+(R:ℝ)*p)<=1:=by
 induction R with
 | zero=>simp
 | succ R ih=>
  have a:0<=(1-p)^R:=pow_nonneg (by linarith) R;rw[show (1-p)^(R+1)*(1+((R+1:ℕ):ℝ)*p)=(1-p)^R*(1+(R:ℝ)*p)-(1-p)^R*(((R:ℝ)+1)*p^2) by push_cast;rw[pow_succ];ring]
  have:0<=(1-p)^R*(((R:ℝ)+1)*p^2):=(by positivity);linarith
theorem bernoulli_amp_bound (n:ℕ) {p:ℝ} (hp:1/(8*((n:ℝ)+1))<=p) (hp1:p<=1):(1-p)^(64*(n+1)^2)<=1/(4*((2*n+2:ℕ):ℝ)):=by
 have b:=bernoulli_inv_le p (64*(n+1)^2) (le_trans (by positivity) hp) hp1;have a:4*((2*n+2:ℕ):ℝ)<=1+((64*(n+1)^2:ℕ):ℝ)*p:=by have c:=mul_le_mul_of_nonneg_left hp (by positivity:(0:ℝ)<=((64*(n+1)^2:ℕ):ℝ));rw[show ((64*(n+1)^2:ℕ):ℝ)*(1/(8*((n:ℝ)+1)))=8*((n:ℝ)+1) by have:(0:ℝ)<(n:ℝ)+1:=(by positivity);push_cast;field_simp;ring] at c;push_cast at c ⊢;linarith
 rw[le_div_iff₀ (by positivity)];exact le_trans (mul_le_mul_of_nonneg_left a (pow_nonneg (by linarith) _)) b
def bigOmega (X:ℕ):ℕ:=X.factorization.sum λ _ e=>e
lemma bigOmega_mul {u v:ℕ} (hu:u≠0) (hv:v≠0):bigOmega (u*v)=bigOmega u+bigOmega v:=by unfold bigOmega;rw[Nat.factorization_mul hu hv];exact Finsupp.sum_add_index' (λ _=>rfl) (λ _ _ _=>rfl)
lemma bigOmega_pow (b e:ℕ):bigOmega (b^e)=e*bigOmega b:=by
 unfold bigOmega;rw[Nat.factorization_pow]
 induction e with | zero=>simp | succ e ih=>rw[add_smul,one_smul,Finsupp.sum_add_index' (λ _=>rfl) (λ _ _ _=>rfl),ih];ring
lemma bigOmega_pos_of_two_le {X:ℕ} (hX:2<=X):1<=bigOmega X:=by set p:=X.minFac;have b:p.Prime:=minFac_prime (by omega);have a:1<=X.factorization p:=(b.dvd_iff_one_le_factorization (by omega)).mp (minFac_dvd X);exact le_trans a (single_le_sum (f:=λ q=>X.factorization q) (λ _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt a)))
lemma bigOmega_ge_two_of_composite {X:ℕ} (hX:2<=X) (hcomp:¬ X.Prime):2<=bigOmega X:=by
 set p:=X.minFac;have b:p.Prime:=minFac_prime (by omega);set q:=X/p;have a:p*q=X:=mul_div_cancel' (minFac_dvd X);have c:2<=q:=by by_contra hlt;have f:0<q:=_pz λ h0=>(by rw[h0,mul_zero] at a;omega);have d:q=1:=(by omega);rw[d,mul_one] at a;exact hcomp (a▸b)
 rw[<-a,bigOmega_mul b.ne_zero (by omega)];have:=bigOmega_pos_of_two_le b.two_le;have:=bigOmega_pos_of_two_le c;omega
lemma two_pow_bigOmega_le {X:ℕ} (hX:1<=X):2^bigOmega X<=X:=by
 unfold bigOmega;conv_rhs=>rw[<-Nat.prod_factorization_pow_eq_self (by omega:X≠0)]
 rw[Finsupp.sum,Finsupp.prod,<-prod_pow_eq_pow_sum];exact prod_le_prod (f:=λ p=>2^X.factorization p) (g:=λ p=>p^X.factorization p) λ p hp=>Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors (by rwa[<-Nat.support_factorization])).two_le _
lemma bigOmega_lt_of_lt_two_pow {N n:ℕ} (hN:1<=N) (hlt:N<2^n):bigOmega N<n:=
 (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (lt_of_le_of_lt (two_pow_bigOmega_le hN) hlt)
def qWeight (X:ℕ):ℕ:=if 2<=X then 2*bigOmega X-1 else 0
def qBudget (X:ℕ):ℕ:=if 2<=X then 2*bigOmega X-2 else 0
lemma qWeight_mul_split {u v:ℕ} (hu:2<=u) (hv:2<=v):qWeight u+qWeight v+1=qWeight (u*v):=by
 have:=bigOmega_pos_of_two_le hu;have:=bigOmega_pos_of_two_le hv;have a:2<=u*v:=by nlinarith
 simp only[qWeight,hu,hv,a,↓reduceIte,bigOmega_mul (by omega:u≠0) (by omega:v≠0)];omega
lemma qBudget_mul_split {u v:ℕ} (hu:2<=u) (hv:2<=v):qBudget u+qBudget v+2=qBudget (u*v):=by
 have:=bigOmega_pos_of_two_le hu;have:=bigOmega_pos_of_two_le hv;have a:2<=u*v:=by nlinarith
 simp only[qBudget,hu,hv,a,↓reduceIte,bigOmega_mul (by omega:u≠0) (by omega:v≠0)];omega
lemma qBudget_pow_drop {b e:ℕ} (hb:2<=b) (he:2<=e):qBudget b+1<qBudget (b^e):=by
 have:=bigOmega_pos_of_two_le hb;have a:2<=b^e:=le_trans hb (by simpa using pow_le_pow_right (by omega:0<b) (by omega:1<=e))
 simp only[qBudget,hb,a,↓reduceIte,bigOmega_pow];have:=Nat.mul_le_mul_right (bigOmega b) he;omega
def QueueGood (N S_len:ℕ) (slots:ℕ->ℕ) (tail i:ℕ):Prop:=1<=tail/\tail<=S_len/\(∀ j<tail,1<=slots j/\slots j∣N)/\(∀ p,p.Prime->p∣N->∃ j<tail,p∣slots j)/\tail+∑ j∈Ico i tail,qBudget (slots j)<=S_len/\(∀ j<min i tail,2<=slots j->¬ (slots j).Prime->∀ p,p.Prime->p∣slots j->∃ m,j<m/\m<tail/\p∣slots m)
theorem queue_init_good {N n:ℕ} (hN:1<=N) (hNlt:N<2^n):QueueGood N (2*n+2) (λ j=>if j=0 then N else 1) 1 0:=by
 refine ⟨le_rfl,by omega,λ j hj=>by rw[show j=0 by omega];simp[hN],λ p _ hpd=>⟨0,by omega,by simpa using hpd⟩,?_,λ j hj=>by omega⟩
 rw[show Ico 0 1={0} by decide,sum_singleton];simp only[↓reduceIte,qBudget];have:=bigOmega_lt_of_lt_two_pow hN hNlt;split_ifs<;>omega
theorem queue_step_noop {N S_len:ℕ} {slots:ℕ->ℕ} {tail i:ℕ} (hg:QueueGood N S_len slots tail i) (hskip:tail<=i\/slots i<=1\/(slots i).Prime):QueueGood N S_len slots tail (i+1):=by
 obtain ⟨k,b,c,d,f,a⟩:=hg;refine ⟨k,b,c,d,le_trans (Nat.add_le_add_left (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.le_succ i))) tail) f,?_⟩;intro j hj h2 hnp p hp hpd;by_cases l:j < i
 . exact a j (by omega) h2 hnp p hp hpd
 . have g:j=i:=(by omega);subst g;rcases hskip with h | h | h
   . omega
   . omega
   . exact absurd h hnp
private lemma _Y {N r tail tail' i:ℕ} {q slots':ℕ->ℕ} (hg:QueueGood N r q tail i) (hi:i<tail) (htl:tail<=tail') (htle':tail'<=r) (u:∀ j<tail,slots' j=q j) (t:∀ j,tail<=j->j<tail'->1<=slots' j/\slots' j∣N) (hbud':tail'+∑ j∈Ico (i+1) tail',qBudget (slots' j)<=r) (s:∀ p,p.Prime->p∣q i->∃ m,i<m/\m<tail'/\p∣slots' m):QueueGood N r slots' tail' (i+1):=by
 obtain ⟨l,_,c,d,_,a⟩:=hg;refine ⟨by omega,htle',?_,λ p hp hpd=>by obtain ⟨j,hj,n⟩:=d p hp hpd;exact ⟨j,by omega,by rwa[u j hj]⟩,hbud',?_⟩
 . intro j hj;by_cases b:j<tail
   . rw[u j b];exact c j b
   . exact t j (by omega) hj
 intro j hj h2 hnp p hp hpd;rw[u j (by omega)] at h2 hnp hpd;by_cases k:j < i
 . obtain ⟨m,g,h,o⟩:=a j (by omega) h2 hnp p hp hpd;exact ⟨m,g,by omega,by rwa[u m h]⟩
 . have f:j=i:=(by omega);subst f;exact s p hp hpd
theorem queue_step_split {N S_len:ℕ} {slots:ℕ->ℕ} {tail i u:ℕ} (hg:QueueGood N S_len slots tail i) (hi:i<tail) (hu1:1<u) (huX:u<slots i) (hudvd:u∣slots i):let v:=slots i/u;let slots':=update (update slots tail u) (tail+1) v;tail+1<S_len/\QueueGood N S_len slots' (tail+2) (i+1):=by
 dsimp only;set X:=slots i;set v:=X/u;have a:u*v=X:=mul_div_cancel' hudvd;have f:2<=v:=by by_contra h;nlinarith
 have c:2<=X:=by omega
 have k:2<=qBudget X:=by
  have:=bigOmega_ge_two_of_composite c λ hp=>by rcases hp.eq_one_or_self_of_dvd u hudvd with h | h<;>omega
  simp only[qBudget,c,↓reduceIte];omega
 have n:∑ j∈Ico i tail,qBudget (slots j)=qBudget X+∑ j∈Ico (i+1) tail,qBudget (slots j):=sum_eq_sum_Ico_succ_bot hi _;have l:=hg.2.2.2.2.1;set slots':=update (update slots tail u) (tail+1) v;have d:∀ j<tail,slots' j=slots j:=λ j hj=>by simp[slots',show j≠tail+1 by omega,show j≠tail by omega]
 have b:slots' tail=u:=by simp[slots']
 have ht1':slots' (tail+1)=v:=by simp[slots']
 refine ⟨by omega,_Y hg hi (by omega) (by omega) d ?_ ?_ ?_⟩
 . intro j hj1 hj2;by_cases g:j=tail
   . subst g;rw[b];exact ⟨by omega,hudvd.trans (hg.2.2.1 i hi).2⟩
   . rw[show j=tail+1 by omega,ht1'];exact ⟨by omega,dvd_trans ⟨u,by rw[mul_comm,a]⟩ (hg.2.2.1 i hi).2⟩
 . rw[show Ico (i+1) (tail+2)=insert (tail+1) (insert tail (Ico (i+1) tail)) by ext j;simp only[mem_Ico,mem_insert];omega,
    sum_insert (by simp),sum_insert (by simp),ht1',b,sum_congr rfl λ j hj=>by rw[d j (mem_Ico.mp hj).2]]
   have m:=qBudget_mul_split (by omega:2<=u) f;rw[a] at m;omega
 . intro p hp hpd;change p∣X at hpd;rw[<-a] at hpd;rcases hp.dvd_mul.mp hpd with hpu | hpv
   . exact ⟨tail,by omega,by omega,by rwa[b]⟩
   . exact ⟨tail+1,by omega,by omega,by rwa[ht1']⟩
theorem queue_step_power {N S_len:ℕ} {slots:ℕ->ℕ} {tail i b e:ℕ} (hg:QueueGood N S_len slots tail i) (hi:i<tail) (hb:2<=b) (he:2<=e) (hbe:b^e=slots i):let slots':=update slots tail b;tail<S_len/\QueueGood N S_len slots' (tail+1) (i+1):=by
 dsimp only;have c:=qBudget_pow_drop hb he;rw[hbe] at c;have g:∑ j∈Ico i tail,qBudget (slots j)=qBudget (slots i)+∑ j∈Ico (i+1) tail,qBudget (slots j):=sum_eq_sum_Ico_succ_bot hi _;have f:=hg.2.2.2.2.1;set slots':=update slots tail b;have d:∀ j<tail,slots' j=slots j:=λ j hj=>by simp[slots',show j≠tail by omega]
 have a:slots' tail=b:=by simp[slots']
 refine ⟨by omega,_Y hg hi (by omega) (by omega) d ?_ ?_ ?_⟩
 . intro j hj1 hj2;rw[show j=tail by omega,a];exact ⟨by omega,dvd_trans (by rw[<-hbe];exact dvd_pow_self b (by omega)) (hg.2.2.1 i hi).2⟩
 . rw[show Ico (i+1) (tail+1)=insert tail (Ico (i+1) tail) by ext j;simp only[mem_Ico,mem_insert];omega,
    sum_insert (by simp),a,sum_congr rfl λ j hj=>by rw[d j (mem_Ico.mp hj).2]];omega
 . intro p hp hpd;rw[<-hbe] at hpd;exact ⟨tail,by omega,by omega,by rw[a];exact hp.dvd_of_dvd_pow hpd⟩
theorem queue_complete_primes {N S_len:ℕ} {slots:ℕ->ℕ} {tail:ℕ} (hg:QueueGood N S_len slots tail S_len) (p:ℕ) (hp:p.Prime) (hpd:p∣N):∃ j<S_len,slots j=p:=by
 obtain ⟨_,o,f,g,_,b⟩:=hg;let S:=(range tail).filter (λ j=>p∣slots j);have c:S.Nonempty:=by obtain ⟨j,hj,k⟩:=g p hp hpd;exact ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,k⟩⟩
 set jS:=S.max' c;have a:jS∈S:=max'_mem S c;simp only[S,mem_filter,mem_range] at a;have d:2<=slots jS:=le_trans hp.two_le (le_of_dvd (by have:=(f jS a.1).1;omega) a.2);have h:(slots jS).Prime:=by
  by_contra hnp;obtain ⟨m,q,l,n⟩:=b jS (by omega) d hnp p hp a.2
  have:=le_max' S m (mem_filter.mpr ⟨mem_range.mpr l,n⟩);omega
 rcases h.eq_one_or_self_of_dvd p a.2 with h1 | hs
 . exact absurd h1 hp.ne_one
 . exact ⟨jS,by omega,hs.symm⟩
theorem queue_final_verify_sound {M N S_len:ℕ} {slots:ℕ->ℕ} (hver:(N=0/\2<=M)\/(0<N/\∃ j<S_len,1<slots j/\slots j<=M/\N % slots j=0)):∃ d:ℕ,1<d/\d<=M/\d∣N:=by
 rcases hver with ⟨rfl,hM⟩ | ⟨_,j,_,h1,hM,hmod⟩
 . exact ⟨2,by omega,hM,dvd_zero 2⟩
 . exact ⟨slots j,h1,hM,dvd_of_mod_eq_zero hmod⟩
theorem queue_final_verify_complete {M N S_len:ℕ} {slots:ℕ->ℕ} {tail:ℕ} (_hN:0<N) (hg:QueueGood N S_len slots tail S_len) (hex:∃ d:ℕ,1<d/\d<=M/\d∣N):∃ j<S_len,1<slots j/\slots j<=M/\N % slots j=0:=by obtain ⟨d,h,g,c⟩:=hex;set p:=d.minFac;have f:p.Prime:=minFac_prime (by omega);have a:=minFac_dvd d;obtain ⟨j,hj,b⟩:=queue_complete_primes hg p f (a.trans c);exact ⟨j,hj,by rw[b];exact f.one_lt,by rw[b];exact le_trans (le_of_dvd (by omega) a) g,by rw[b];exact Nat.mod_eq_zero_of_dvd (a.trans c)⟩
theorem queue_prob_three_fourths (n:ℕ):let S_len:=2*n+2;(1:ℝ)-(S_len:ℝ)*(1/(4*(S_len:ℝ)))=3/4/\(1:ℝ)<=2*(3/4:ℝ):=by
 have:((2*n+2:ℕ):ℝ)≠0:=by positivity
 exact ⟨by field_simp;ring,by norm_num⟩
end Phase2
namespace Phase3
open PEqualBQP PEqualBQP.UniformLanguages
open Phase1 hiding W
open Lang hiding read acc pS
open Infra hiding UB
abbrev R:=Lang.read
abbrev UB:=UBlock
abbrev SB(w:Nat->Fin 2):=Holds (SatB w)
abbrev V(w:Nat->Fin 2)(W a:Nat):=readNat w a W
@[simp] lemma r0(a:Nat)(l:Env):R 0 (a::l)=a:=rfl
@[simp] lemma rS(i a:Nat)(l:Env):R (i+1) (a::l)=R i l:=rfl
structure NE where
 val:Env->Nat
 ok:Num val
structure NEnv where
 fn:Env->Env
 ok:∀ i,Num (fun v=>R i (fn v))
abbrev kc(k:Nat):NE:=⟨fun _=>k,.const k⟩
abbrev vr(i:Nat):NE:=⟨R i,.var i⟩
abbrev lf(x:NE):NE:=⟨fun v=>x.val v.tail,x.ok.lift⟩
abbrev cd(a b x y:NE):NE:=⟨fun v=>if a.val v<b.val v then x.val v else y.val v,a.ok.cond b.ok x.ok y.ok⟩
abbrev eqc(a b x y:NE):NE:=⟨fun v=>if a.val v=b.val v then x.val v else y.val v,a.ok.iteEq b.ok x.ok y.ok⟩
abbrev bLen{P:Env->Prop}(B:UB P (R 0)):NE:=⟨B.len,B.len_num⟩
abbrev n0:NEnv:=⟨fun _=>[],fun _=>.const 0⟩
abbrev nc(x:NE)(xs:NEnv):NEnv:=⟨fun v=>x.val v::xs.fn v,fun i=>by cases i with | zero=>exact x.ok | succ i=>exact xs.ok i⟩
instance:Add NE:=⟨fun x y=>⟨fun v=>x.val v+y.val v,x.ok.add y.ok⟩⟩
instance:Sub NE:=⟨fun x y=>⟨fun v=>x.val v-y.val v,x.ok.sub y.ok⟩⟩
instance:Mul NE:=⟨fun x y=>⟨fun v=>x.val v*y.val v,x.ok.mul y.ok⟩⟩
instance(n:Nat):OfNat NE n:=⟨kc n⟩
@[simp] lemma nA(x y:NE)(v):(x+y).val v=x.val v+y.val v:=rfl
@[simp] lemma nS(x y:NE)(v):(x-y).val v=x.val v-y.val v:=rfl
@[simp] lemma nM(x y:NE)(v):(x*y).val v=x.val v*y.val v:=rfl
@[simp] lemma nK(n:Nat)(v):(no_index (OfNat.ofNat n):NE).val v=n:=rfl
abbrev v0:=vr 0
abbrev v1:=vr 1
abbrev v2:=vr 2
abbrev v3:=vr 3
abbrev v4:=vr 4
abbrev v5:=vr 5
abbrev v6:=vr 6
abbrev v7:=vr 7
abbrev v8:=vr 8
abbrev v9:=vr 9
abbrev v10:=vr 10
abbrev v11:=vr 11
abbrev v12:=vr 12
abbrev a1(x):=nc x n0
abbrev a2(x y):=nc x (a1 y)
abbrev a3(x y z):=nc x (a2 y z)
abbrev a4(x y z u):=nc x (a3 y z u)
abbrev a5(x y z u t):=nc x (a4 y z u t)
abbrev a6(x y z u t s):=nc x (a5 y z u t s)
abbrev a7(x y z u t s q):=nc x (a6 y z u t s q)
abbrev a8(x y z u t s q p):=nc x (a7 y z u t s q p)
abbrev a9(x y z u t s q p r):=nc x (a8 y z u t s q p r)
abbrev a10(x y z u t s q p r o):=nc x (a9 y z u t s q p r o)
abbrev a11(x y z u t s q p r o m):=nc x (a10 y z u t s q p r o m)
abbrev a12(x y z u t s q p r o m k):=nc x (a11 y z u t s q p r o m k)
@[simp] abbrev T(i:Nat)(v:Env):=R i v<R 0 v
@[simp] abbrev B(i w:Nat)(v:Env):=R i v+R w v<=R 0 v
@[simp] abbrev P2(v):=T 1 v/\T 2 v
@[simp] abbrev P3(v):=P2 v/\T 3 v
@[simp] abbrev Q12(v):=T 1 v/\B 3 2 v/\B 4 2 v
@[simp] abbrev P32(v):=P2 v/\B 4 3 v/\B 5 3 v
@[simp] abbrev P33(v):=P32 v/\B 6 3 v
@[simp] abbrev P34(v):=P33 v/\B 7 3 v
@[simp] abbrev P35(v):=P34 v/\B 8 3 v
lemma tRm(gs:List (NE×NE))(d:NE):GateStream (fun v=>toRaw (d.val v) (gs.map fun p=>(p.1.val v,p.2.val v))):=by
 induction gs generalizing d with
 | nil=>exact .nil
 | cons p gs ih=>convert (GateStream.rnand p.1.ok p.2.ok d.ok).append (ih (d+1)) using 1;funext v;rfl
def ubGates{P:Env->Prop}(gs:List (NE×NE))(hP:∀ v,P v->Holds Prior (R 0 v) (gs.map fun p=>(p.1.val v,p.2.val v)):=by intro _ h;simp[Holds,Prior] at h ⊢;omega):UB P (R 0):=
 ⟨fun v=>gs.map fun p=>(p.1.val v,p.2.val v),fun _=>gs.length,.const gs.length,fun _=>List.length_map ..,hP,tRm gs v0⟩
def uL{P Q:Env->Prop}(k s:NE)(B:UB Q (R 0))(a:NEnv)
    (hQ:∀ u,P u.tail/\R 0 u<k.val u.tail->Q ((R 0 u.tail+R 0 u*s.val u.tail)::a.fn u):=by intro _ h;simp at h ⊢;omega)
    (hl:∀ v i,i<k.val v->B.len ((R 0 v+i*s.val v)::a.fn (i::v))=s.val v:=by intros;rfl):UB P (R 0):=
 let p:=nc (lf v0+v0*lf s) a;let hl' v i (hi:i<k.val v):=(B.len_eq _).trans (hl v i hi)
 ⟨fun v=>(List.range (k.val v)).flatMap (fun i=>B.code (p.fn (i::v))),fun v=>k.val v*s.val v,k.ok.mul s.ok,
  fun v=>flatMap_range_length _ _ _ (hl' v),
  fun v hv=>(holds_flatMap_range_iff Prior (R 0 v) (k.val v) (s.val v) _ (hl' v)).mpr (fun i hi=>B.prior _ (hQ (i::v) ⟨hv,hi⟩)),
  by convert GateStream.loop k.ok (.comp B.stream p.fn p.ok) using 1;funext v;exact toRaw_flatMap_range (R 0 v) (k.val v) (s.val v) _ (hl' v)⟩
def uS{P:Env->Prop}(B:UB P (R 0))(l:NE)(he:∀ v,B.len v=l.val v:=by intro _;simp[uL];try omega):UB P (R 0):=
 ⟨B.code,l.val,l.ok,fun v=>(B.len_eq v).trans (he v),B.prior,B.stream⟩
def u0{P Q:Env->Prop}(B:UB Q (R 0))(a:NEnv)(hQ:∀ v,P v->Q (R 0 v::a.fn v):=by intro _ h;simp[uL] at h ⊢;try omega):UB P (R 0):=
 let p:=nc v0 a;⟨fun v=>B.code (p.fn v),fun v=>B.len (p.fn v),B.len_num.comp p.fn p.ok,fun _=>B.len_eq _,fun v hv=>B.prior _ (hQ v hv),.comp B.stream p.fn p.ok⟩
def uC{P Q:Env->Prop}(B1:UB P (R 0))(B2:UB Q (R 0))(a:NEnv)(hQ:∀ v,P v->Q ((R 0 v+B1.len v)::a.fn v):=by intro _ h;simp[uL] at h ⊢;try omega):UB P (R 0):=
 let p:=nc (v0+bLen B1) a
 ⟨fun v=>B1.code v++B2.code (p.fn v),fun v=>B1.len v+B2.len (p.fn v),B1.len_num.add (B2.len_num.comp p.fn p.ok),
  fun v=>by simp[B1.len_eq,B2.len_eq],fun v hv=>holdsCat.mpr ⟨B1.prior v hv,by rw[B1.len_eq];exact B2.prior _ (hQ v hv)⟩,
  by convert B1.stream.append (.comp B2.stream p.fn p.ok) using 1;funext v;rw[toRaw_append,B1.len_eq];rfl⟩
@[simp] lemma uS_len{P}(B:UB P (R 0))(l he v):(uS B l he).len v=l.val v:=rfl
@[simp] lemma u0_len{P Q}(B:UB Q (R 0))(a h v):(u0 (P:=P) B a h).len v=B.len (R 0 v::a.fn v):=rfl
@[simp] lemma uC_len{P Q}(B1:UB P (R 0))(B2:UB Q (R 0))(a h v):(uC B1 B2 a h).len v=B1.len v+B2.len ((R 0 v+B1.len v)::a.fn v):=rfl
section
variable {w:Nat->Fin 2}
structure HB(w:Nat->Fin 2)(b:Nat)(cs:List (Nat×Nat)):Prop where val:SB w b cs
lemma h0{P Q}{B:UB Q (R 0)}{a hQ b v}(h:HB w b ((u0 (P:=P) B a hQ).code (b::v))):HB w b (B.code (b::a.fn (b::v))):=⟨h.val⟩
lemma unCv{P Q}{B1:UB P (R 0)}{B2:UB Q (R 0)}{a hQ v}(h:SB w (R 0 v) ((uC B1 B2 a hQ).code v)):SB w (R 0 v) (B1.code v)/\SB w (R 0 v+B1.len v) (B2.code ((R 0 v+B1.len v)::a.fn v)):=by
 have ⟨h1,h2⟩:=holdsCat.mp h;rw[B1.len_eq] at h2;exact ⟨h1,h2⟩
lemma hs{P Q}{B1:UB P (R 0)}{B2:UB Q (R 0)}{a hQ b v}(h:HB w b ((uC B1 B2 a hQ).code (b::v))):HB w b (B1.code (b::v))/\HB w (b+B1.len (b::v)) (B2.code ((b+B1.len (b::v))::a.fn (b::v))):=by
 have ⟨h1,h2⟩:=holdsCat.mp h.val;rw[B1.len_eq] at h2;exact ⟨⟨h1⟩,⟨h2⟩⟩
lemma h0c{P Q S}{B0:UB Q (R 0)}{B1:UB S (R 0)}{a0 a1 h0 h1 b v}(h:HB w b ((uC (u0 (P:=P) B0 a0 h0) B1 a1 h1).code (b::v))):HB w b (B0.code (b::a0.fn (b::v)))/\HB w (b+B0.len (b::a0.fn (b::v))) (B1.code ((b+B0.len (b::a0.fn (b::v)))::a1.fn (b::v))):=by
 have ⟨x,y⟩:=hs h;exact ⟨⟨x.val⟩,y⟩
lemma hL{P Q}{k s:NE}{B:UB Q (R 0)}{a hQ hl b v}(h:HB w b ((uL (P:=P) k s B a hQ hl).code (b::v))):∀ i<k.val (b::v),HB w (b+i*s.val (b::v)) (B.code ((b+i*s.val (b::v))::a.fn (i::b::v))):=
 fun i hi=>⟨(holds_flatMap_range_iff (SatB w) b (k.val (b::v)) (s.val (b::v)) _ (fun j hj=>(B.len_eq _).trans (hl (b::v) j hj))).mp h.val i hi⟩
lemma rE{a W v}(b:Nat)(h:V w W a=v)(e:a=b:=by omega):V w W b=v:=e▸h
lemma wE{a v}(b:Nat)(h:w a=v)(e:a=b:=by omega):w b=v:=e▸h
lemma vLt(w:Nat->Fin 2)(a W:Nat):V w W a<2^W:=readNat_lt w a W
abbrev mE:=@Nat.mod_eq_of_lt
abbrev mL:=@Nat.mod_lt
abbrev mR:=@Nat.min_le_right
abbrev mD:=@Nat.min_def
abbrev tC:=@List.tail_cons
lemma dPs{a W t:Nat}(ht:t<W):a/2^(W-(t+1))=2*(a/2^(W-t))+(a/2^(W-1-t)) % 2:=by rw[show W-(t+1)=W-1-t by omega,show W-t=(W-1-t)+1 by omega,pow_succ,<-Nat.div_div_eq_div_mul];omega
lemma readNat_eq_of_bits{a b W}(h:∀ i<W,w (a+i)=w (b+i)):readNat w a W=readNat w b W:=by
 induction W generalizing a b with | zero=>rfl | succ W ih=>rw[readNat,readNat,show w a=w b from by simpa using h 0 (Nat.zero_lt_succ W),ih (a:=a+1) (b:=b+1) fun i hi=>by simpa[add_assoc,add_comm 1 i] using h (i+1) (by omega)]
lemma readNat_zero_of_bits{a W}(h:∀ i<W,w (a+i)=0):readNat w a W=0:=by
 induction W generalizing a with | zero=>rfl | succ W ih=>rw[readNat,show w a=0 from by simpa using h 0 (Nat.zero_lt_succ W),ih (a:=a+1) fun i hi=>by simpa[add_assoc,add_comm 1 i] using h (i+1) (by omega)];rfl
lemma readNat_pow2_of_bits{a W j}(h:∀ i<W,w (a+i)=if i=j then 1 else 0):readNat w a W=if j<W then 2^j else 0:=by
 induction W generalizing a j with
 | zero=>simp[readNat]
 | succ W ih=>
  rw[readNat];have h0:=h 0 (Nat.zero_lt_succ W);simp only[add_zero] at h0
  cases j with
  | zero=>rw[h0,readNat_zero_of_bits (a:=a+1) fun i hi=>by have:=h (i+1) (by omega);simp at this;rwa[show a+1+i=a+(i+1) by omega]];simp
  | succ j=>rw[h0,ih (a:=a+1) (j:=j) fun i hi=>by have:=h (i+1) (by omega);simp at this;rwa[show a+1+i=a+(i+1) by omega]];simp only[Nat.zero_ne_add_one,↓reduceIte,Fin.val_zero,zero_add];split_ifs<;>[rw[pow_succ'];omega;omega;rfl]
lemma readNat_bitNot_of_bits{a b W}(h:∀ i<W,w (b+i)=1-w (a+i)):readNat w b W+readNat w a W=2^W-1:=by
 induction W generalizing a b with
 | zero=>simp[readNat]
 | succ W ih=>
  rw[readNat,readNat];have h0:=h 0 (Nat.zero_lt_succ W);simp only[add_zero] at h0
  have h1:=ih (a:=a+1) (b:=b+1) fun i hi=>by simpa[add_assoc,add_comm 1 i] using h (i+1) (by omega)
  have:1<=2^W:=Nat.one_le_pow W 2 (by decide);have:(w b).val+(w a).val=1:=by rw[h0];generalize w a=x;fin_cases x<;>decide
  rw[pow_succ'];omega
lemma readNat_top_bit_zero{a W}(hW:1<=W):w (a+(W-1))=0↔2*readNat w a W<2^W:=by
 have hb:=readNat_bit w a W (W-1) (by omega);have:=readNat_lt w a W
 have:2^W=2*2^(W-1):=by conv_lhs=>rw[<-Nat.sub_add_cancel hW,pow_succ']
 have hp:0<2^(W-1):=Nat.two_pow_pos _;rw[mE (by rw[Nat.div_lt_iff_lt_mul hp];omega)] at hb
 refine ⟨fun hz=>by rw[hz] at hb;have:=Nat.lt_of_div_eq_zero hp hb;omega,fun h2=>?_⟩
 rw[Nat.div_eq_of_lt (by omega)] at hb;generalize w (a+(W-1))=c at hb ⊢;fin_cases c<;>simp at hb ⊢
lemma readNat_even_iff{a W}(hW:1<=W):readNat w a W % 2=0↔w a=0:=by cases W with | zero=>omega | succ W=>rw[readNat];generalize w a=c;fin_cases c<;>simp
lemma f1(p:Prop)[Decidable p]:(if p then (1:Fin 2) else 0)=1↔p:=by by_cases h:p<;>simp[h]
lemma wP{X W}(h:1<V w W X):1<=W:=by by_contra h0;have:W=0:=(by omega);subst this;simp[readNat] at h
lemma sLe{K:Nat}(f:Fin K->Prop)[∀ i,Decidable (f i)]:(∑ i:Fin K,if f i then 1 else 0)<=K:=le_trans (Finset.sum_le_sum fun i _=>(by split_ifs<;>omega:(if f i then 1 else 0)<=1)) (by simp)
def ubNot:UB (T 1) (R 0):=ubGates [(v1,v1)]
@[simp] lemma ubNot_len(v):ubNot.len v=1:=rfl
lemma ubNot_sat{b a}(h:SB w b (ubNot.code [b,a])):w b=1-w a:=by rcases h with ⟨g0,-⟩;simp[SatB] at g0;rw[g0];generalize w a=x;fin_cases x<;>decide
def ubConst0:UB (T 1) (R 0):=ubNot
@[simp] lemma ubConst0_len(v):ubConst0.len v=1:=rfl
lemma ubConst0_sat{b z1}(hz1:w z1=1)(h:SB w b (ubConst0.code [b,z1])):w b=0:=by rw[ubNot_sat h,hz1];decide
def ubConst1:UB (T 1) (R 0):=ubNot
@[simp] lemma ubConst1_len(v):ubConst1.len v=1:=rfl
lemma ubConst1_sat{b z0}(hz0:w z0=0)(h:SB w b (ubConst1.code [b,z0])):w b=1:=by rw[ubNot_sat h,hz0];decide
def ubEven:UB (T 1) (R 0):=ubNot
@[simp] lemma ubEven_len(v):ubEven.len v=1:=rfl
lemma ubEven_sat{b W x}(hW:1<=W)(h:SB w b (ubEven.code [b,x])):w b=if V w W x % 2=0 then 1 else 0:=by rw[ubNot_sat h];simp only[readNat_even_iff hW];generalize w x=c;fin_cases c<;>decide
def ubWireCopy:UB (T 1) (R 0):=ubGates [(v1,v1),(v0,v0)]
@[simp] lemma ubWireCopy_len(v):ubWireCopy.len v=2:=rfl
lemma ubWireCopy_sat{b a}(h:SB w b (ubWireCopy.code [b,a])):w (b+1)=w a:=by rcases h with ⟨g0,g1,-⟩;simp[SatB] at g0 g1;rw[g1,g0];generalize w a=x;fin_cases x<;>decide
def ubAnd:UB P2 (R 0):=ubGates [(v1,v2),(v0,v0)]
@[simp] lemma ubAnd_len(v):ubAnd.len v=2:=rfl
lemma ubAnd_sat{b x y}(h:SB w b (ubAnd.code [b,x,y])):w (b+1)=w x*w y:=by rcases h with ⟨g0,g1,-⟩;simp[SatB] at g0 g1;rw[g1,g0];generalize w x=u,w y=t;fin_cases u<;>fin_cases t<;>decide
def ubOr:UB P2 (R 0):=ubGates [(v1,v1),(v2,v2),(v0,v0+1)]
@[simp] lemma ubOr_len(v):ubOr.len v=3:=rfl
lemma ubOr_sat{b x y}(h:SB w b (ubOr.code [b,x,y])):w (b+2)=if w x=1\/w y=1 then 1 else 0:=by rcases h with ⟨g0,g1,g2,-⟩;simp[SatB] at g0 g1 g2;rw[g2,g0,g1];generalize w x=u,w y=t;fin_cases u<;>fin_cases t<;>decide
def ubXor:UB P2 (R 0):=ubGates [(v1,v2),(v1,v0),(v2,v0),(v0+1,v0+2)]
@[simp] lemma ubXor_len(v):ubXor.len v=4:=rfl
lemma ubXor_sat{b x y}(h:SB w b (ubXor.code [b,x,y])):w (b+3)=w x+w y:=by rcases h with ⟨g0,g1,g2,g3,-⟩;simp[SatB] at g0 g1 g2 g3;rw[g3,g1,g2,g0];generalize w x=u,w y=t;fin_cases u<;>fin_cases t<;>decide
def ubMux1:UB P3 (R 0):=ubGates [(v1,v1),(v1,v2),(v0,v3),(v0+1,v0+2)]
@[simp] lemma ubMux1_len(v):ubMux1.len v=4:=rfl
lemma ubMux1_sat{b c x y}(h:SB w b (ubMux1.code [b,c,x,y])):w (b+3)=if w c=1 then w x else w y:=by rcases h with ⟨g0,g1,g2,g3,-⟩;simp[SatB] at g0 g1 g2 g3;rw[g3,g1,g2,g0];generalize w c=k,w x=u,w y=t;fin_cases k<;>fin_cases u<;>fin_cases t<;>decide
def ubFA:UB P3 (R 0):=ubGates [(v1,v2),(v1,v0),(v2,v0),(v0+1,v0+2),(v0+3,v3),(v0+3,v0+4),(v3,v0+4),(v0+5,v0+6),(v0+4,v0)]
@[simp] lemma ubFA_len(v):ubFA.len v=9:=rfl
lemma ubFA_sat{b x y c}(h:SB w b (ubFA.code [b,x,y,c])):(w (b+7)).val+2*(w (b+8)).val=(w x).val+(w y).val+(w c).val:=by
 rcases h with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,-⟩;simp[SatB] at g0 g1 g2 g3 g4 g5 g6 g7 g8;rw[g8,g7,g6,g5,g4,g3,g2,g1,g0];generalize w x=u,w y=t,w c=k;fin_cases u<;>fin_cases t<;>fin_cases k<;>decide
def uA4:UB (fun v=>P3 v/\T 4 v) (R 0):=ubGates [(v1,v2),(v0,v0),(v3,v4),(v0+2,v0+2),(v0+1,v0+3),(v0+4,v0+4)] (fun _ h=>by simp[Holds,Prior];omega)
@[simp] lemma uA4_len(v):uA4.len v=6:=rfl
lemma uA4_sat{b c1 c2 c3 c4}(h:SB w b (uA4.code [b,c1,c2,c3,c4])):w (b+5)=if w c1=1/\w c2=1/\w c3=1/\w c4=1 then 1 else 0:=by
 rcases h with ⟨g0,g1,g2,g3,g4,g5,-⟩;simp[SatB] at g0 g1 g2 g3 g4 g5;rw[g5,g4,g3,g2,g1,g0];generalize w c1=a,w c2=b',w c3=c,w c4=d;fin_cases a<;>fin_cases b'<;>fin_cases c<;>fin_cases d<;>decide
def uNB{P:Env->Prop}(wN idx:NE)(hP:∀ u,P u.tail/\R 0 u<wN.val u.tail->idx.val u<R 0 u.tail+R 0 u:=by intro _ h;simp at h ⊢;omega):UB P (R 0):=uS (uL wN 1 ubNot (a1 idx) (fun u hu=>by simpa using hP u hu)) wN
@[simp] lemma uNB_len{P}(wN idx hP v):(uNB (P:=P) wN idx hP).len v=wN.val v:=rfl
lemma uNB_sat{P}{wN idx:NE}{hP b v}(h:SB w b ((uNB (P:=P) wN idx hP).code (b::v))):∀ i<wN.val (b::v),w (b+i)=1-w (idx.val (i::b::v)):=fun i hi=>by
 have hh:HB w b _:=⟨h⟩;dsimp only[uNB,uS] at hh;have h':=hL hh i hi;simp only[nK,mul_one] at h';exact ubNot_sat h'.val
def ubBitNot:UB (B 2 1) (R 0):=uNB v1 (lf v2+v0)
@[simp] lemma ubBitNot_len(v):ubBitNot.len v=R 1 v:=rfl
lemma ubBitNot_bits{b W a}(h:SB w b (ubBitNot.code [b,W,a])):∀ i<W,w (b+i)=1-w (a+i):=fun i hi=>by simpa using uNB_sat h i hi
lemma ubBitNot_sat{b W a}(h:SB w b (ubBitNot.code [b,W,a])):V w W b+V w W a=2^W-1:=readNat_bitNot_of_bits (ubBitNot_bits h)
def uMB{P:Env->Prop}(wN idx:NE)(hP:∀ u,P u.tail/\R 0 u<wN.val u.tail->idx.val u<R 0 u.tail+R 0 u:=by intro _ h;simp at h ⊢;omega):UB P (R 0):=uS (uC (uNB wN idx hP) ubBitNot (a2 wN v0)) (2*wN) (fun _=>by simp[uNB];omega)
lemma uMB_sat{P}{wN idx:NE}{hP b v}(h:SB w b ((uMB (P:=P) wN idx hP).code (b::v))):∀ i<wN.val (b::v),w (b+wN.val (b::v)+i)=w (idx.val (i::b::v)):=fun i hi=>by
 have hh:HB w b _:=⟨h⟩;dsimp only[uMB,uS] at hh;have ⟨h1,h2⟩:=hs hh;simp only[uNB_len,r0] at h2
 rw[ubBitNot_bits h2.val i hi,uNB_sat h1.val i hi];generalize w (idx.val (i::b::v))=u;fin_cases u<;>decide
def ubPack:UB (fun v=>∀ i<R 1 v,R 2 v+i*R 3 v<R 0 v) (R 0):=uMB v1 (lf v2+v0*lf v3) (fun _ h=>by simp at h ⊢;exact lt_of_lt_of_le (h.1 _ h.2) (Nat.le_add_right _ _))
@[simp] lemma ubPack_len(v):ubPack.len v=2*R 1 v:=rfl
lemma ubPack_sat{b W src step}(h:SB w b (ubPack.code [b,W,src,step])):∀ i<W,w (b+W+i)=w (src+i*step):=fun i hi=>by simpa using uMB_sat h i hi
def ubCopy:UB (B 2 1) (R 0):=uMB v1 (lf v2+v0)
@[simp] lemma ubCopy_len(v):ubCopy.len v=2*R 1 v:=rfl
lemma ubCopy_sat{b W src}(h:SB w b (ubCopy.code [b,W,src])):V w W (b+W)=V w W src:=readNat_eq_of_bits fun i hi=>by simpa using uMB_sat h i hi
def ubConst0Bus:UB (T 1) (R 0):=uNB v2 (lf v1)
@[simp] lemma ubConst0Bus_len(v):ubConst0Bus.len v=R 2 v:=rfl
lemma ubConst0Bus_sat{b z1 W}(hz1:w z1=1)(h:SB w b (ubConst0Bus.code [b,z1,W])):V w W b=0:=readNat_zero_of_bits fun i hi=>by have:=uNB_sat h i hi;simp at this;rw[this,hz1];decide
def ubPow2Bus:UB P2 (R 0):=uNB v3 (eqc v0 (lf v4) (lf v1) (lf v2)) (fun _ h=>by simp at h ⊢;split<;>omega)
@[simp] lemma ubPow2Bus_len(v):ubPow2Bus.len v=R 3 v:=rfl
lemma ubPow2Bus_sat{b z0 z1 W j}(hz0:w z0=0)(hz1:w z1=1)(h:SB w b (ubPow2Bus.code [b,z0,z1,W,j])):V w W b=if j<W then 2^j else 0:=
 readNat_pow2_of_bits fun i hi=>by have h1:=uNB_sat h i hi;simp at h1;rw[h1];by_cases hij:i=j<;>simp[hij,hz0,hz1]
def ubMux:UB (fun v=>T 2 v/\B 3 1 v/\B 4 1 v) (R 0):=uS (uC (uL v1 4 ubMux1 (a3 (lf v2) (lf v3+v0) (lf v4+v0))) ubPack (a3 v1 (v0+3) 4) (fun _ _ i hi=>by simp[uL] at hi ⊢;omega)) (6*v1)
@[simp] lemma ubMux_len(v):ubMux.len v=6*R 1 v:=rfl
lemma ubMux_sat{b W c x y}(h:SB w b (ubMux.code [b,W,c,x,y])):V w W (b+5*W)=if w c=1 then V w W x else V w W y:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubMux,uS] at hh;have ⟨h1,h2⟩:=hs hh;simp[uL] at h2;have hp1:=hL h1;have hp2:=ubPack_sat h2.val
 have hb:∀ i<W,w (b+5*W+i)=if w c=1 then w (x+i) else w (y+i):=fun i hi=>by
  have ha:=ubMux1_sat (hp1 i hi).val;have hq:=hp2 i hi;simp at ha hq
  rw[show b+W*4+W+i=b+5*W+i by omega,show b+3+i*4=b+i*4+3 by omega] at hq;exact hq.trans ha
 split_ifs with hc<;>exact readNat_eq_of_bits fun i hi=>by simpa[hc] using hb i hi
def ubAddC:UB (fun v=>B 2 1 v/\B 3 1 v/\T 4 v) (R 0):=
 let lp:UB (fun v=>B 2 1 v/\B 3 1 v/\1<=R 0 v) (R 0):=uL v1 9 ubFA (a3 (lf v2+v0) (lf v3+v0) (lf v0+v0*9-1))
 uS (uC (uC (u0 ubWireCopy (a1 v4)) lp (a3 v1 v2 v3)) ubPack (a3 v1 (v0+9) 9) (fun _ _ i hi=>by simp[lp,uL] at hi ⊢;omega)) (11*v1+2) (fun _=>by simp[lp,uL];omega)
@[simp] lemma ubAddC_len(v):ubAddC.len v=11*R 1 v+2:=rfl
lemma ubAddC_sat{b W x y cin}(h:SB w b (ubAddC.code [b,W,x,y,cin])):V w W (b+10*W+2)+(w (b+9*W+1)).val*2^W=V w W x+V w W y+(w cin).val:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubAddC,uS] at hh;have ⟨hh,hpk⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1;simp[uL] at hpk
 have hc0:=ubWireCopy_sat h0'.val;have hfa:=hL h1;simp only[nA,nS,nM,nK,r0,rS] at hfa;have hp:=ubPack_sat hpk.val
 have hi:∀ k ≤ W,V w k (b+10*W+2)+(w (b+9*k+1)).val*2^k=V w k x+V w k y+(w cin).val:=fun k hk=>by
  induction k with
  | zero=>simpa[readNat] using congrArg Fin.val hc0
  | succ k ih=>
   have hf:=ubFA_sat (hfa k (by omega)).val;have hb:=hp k (by omega);simp only[r0,rS,tC] at hf
   rw[show b+(2+W*9)+W+k=b+10*W+2+k by omega,show b+9+k*9=b+2+k*9+7 by omega] at hb
   rw[show b+2+k*9-1=b+9*k+1 by omega,show b+2+k*9+8=b+9*(k+1)+1 by omega] at hf
   dsimp only[V];rw[readNat_succ_right,readNat_succ_right,readNat_succ_right,hb,pow_succ'];have:=congrArg (·*2^k) hf;linarith[ih (by omega)]
 exact hi W le_rfl
def ubAdd:UB Q12 (R 0):=uS (u0 ubAddC (a4 v2 v3 v4 v1)) (11*v2+2) (fun _=>rfl)
@[simp] lemma ubAdd_len(v):ubAdd.len v=11*R 2 v+2:=rfl
lemma ubAdd_sat{b z0 W x y}(hz0:w z0=0)(h:SB w b (ubAdd.code [b,z0,W,x,y])):V w W (b+10*W+2)=(V w W x+V w W y) % 2^W/\w (b+9*W+1)=if 2^W<=V w W x+V w W y then 1 else 0:=by
 dsimp only[ubAdd,uS] at h;have heq:=ubAddC_sat (h0 (⟨h⟩:HB w b _)).val;simp[hz0] at heq
 have:=vLt w (b+10*W+2) W;have:=vLt w x W;have:=vLt w y W
 refine ⟨by rw[<-heq,Nat.add_mul_mod_self_right,mE (by omega)],?_⟩;generalize w (b+9*W+1)=c at heq ⊢;fin_cases c<;>simp at heq ⊢<;>omega
def ubSub:UB Q12 (R 0):=uS (uC (u0 ubBitNot (a2 v2 v4)) ubAddC (a4 v2 v3 v0 v1)) (12*v2+2)
@[simp] lemma ubSub_len(v):ubSub.len v=12*R 2 v+2:=rfl
lemma ubSub_sat{b z1 W x y}(hz1:w z1=1)(h:SB w b (ubSub.code [b,z1,W,x,y])):w (b+10*W+1)=(if V w W y<=V w W x then 1 else 0)/\(V w W y<=V w W x->V w W (b+11*W+2)=V w W x-V w W y):=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubSub,uS] at hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1
 have:=ubBitNot_sat h0'.val;have ha:=ubAddC_sat h1.val;rw[hz1,show b+W+10*W+2=b+11*W+2 by omega,show b+W+9*W+1=b+10*W+1 by omega,Fin.val_one] at ha
 have:=vLt w (b+11*W+2) W;have:=vLt w x W;have:=vLt w y W;have:1<=2^W:=Nat.one_le_pow W 2 (by decide)
 exact ⟨by generalize w (b+10*W+1)=c at ha ⊢;fin_cases c<;>simp at ha ⊢<;>omega,fun _=>by generalize w (b+10*W+1)=c at ha;fin_cases c<;>simp at ha<;>omega⟩
def ubLe:UB Q12 (R 0):=uS (u0 ubSub (a4 v1 v2 v4 v3)) (12*v2+2) (fun _=>rfl)
@[simp] lemma ubLe_len(v):ubLe.len v=12*R 2 v+2:=rfl
lemma ubLe_sat{b z1 W x y}(hz1:w z1=1)(h:SB w b (ubLe.code [b,z1,W,x,y])):w (b+10*W+1)=if V w W x<=V w W y then 1 else 0:=by dsimp only[ubLe,uS] at h;exact (ubSub_sat hz1 (h0 (⟨h⟩:HB w b _)).val).1
def ubLt:UB Q12 (R 0):=uS (uC ubSub ubNot (a1 (v0+10*v2+1))) (12*v2+3)
@[simp] lemma ubLt_len(v):ubLt.len v=12*R 2 v+3:=rfl
lemma ubLt_sat{b z1 W x y}(hz1:w z1=1)(h:SB w b (ubLt.code [b,z1,W,x,y])):w (b+12*W+2)=if V w W x<V w W y then 1 else 0:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubLt,uS] at hh;have ⟨h0',h1⟩:=hs hh;simp at h1
 rw[wE (b+12*W+2) (ubNot_sat h1.val),(ubSub_sat hz1 h0'.val).1];by_cases hlt:V w W x<V w W y<;>simp[hlt,show (V w W y<=V w W x)↔¬V w W x<V w W y by omega]
def ubEq:UB Q12 (R 0):=uS (uC (uC ubSub ubLe (a4 v1 v2 v3 v4)) ubAnd (a2 (v0+10*v2+1) (v0+22*v2+3))) (24*v2+6)
@[simp] lemma ubEq_len(v):ubEq.len v=24*R 2 v+6:=rfl
lemma ubEq_sat{b z1 W x y}(hz1:w z1=1)(h:SB w b (ubEq.code [b,z1,W,x,y])):w (b+24*W+5)=if V w W x=V w W y then 1 else 0:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubEq,uS] at hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=hs hh;simp at h1 h2
 rw[wE (b+24*W+5) (ubAnd_sat h2.val),(ubSub_sat hz1 h0'.val).1,wE (b+22*W+3) (ubLe_sat hz1 h1.val)]
 by_cases a:V w W y<=V w W x<;>by_cases c:V w W x<=V w W y<;>simp[a,c,show (V w W x=V w W y)↔(V w W y<=V w W x/\V w W x<=V w W y) by omega]
def ubZeroTest:UB (fun v=>T 1 v/\B 3 2 v) (R 0):=
 let lp:UB (fun v=>T 1 v/\B 3 2 v/\1<=R 0 v) (R 0):=uL v2 3 ubOr (a2 (lf v0+v0*3-1) (lf v3+v0))
 uS (uC (uC (u0 ubWireCopy (a1 v1)) lp (a3 v1 v2 v3)) ubNot (a1 (v0+3*v2+1)) (fun _ _=>by simp[lp,uL];omega)) (3*v2+3) (fun _=>by simp[lp,uL];omega)
@[simp] lemma ubZeroTest_len(v):ubZeroTest.len v=3*R 2 v+3:=rfl
lemma ubZeroTest_sat{b z0 W x}(hz0:w z0=0)(h:SB w b (ubZeroTest.code [b,z0,W,x])):w (b+3*W+1)=(if V w W x=0 then 0 else 1)/\w (b+3*W+2)=(if V w W x=0 then 1 else 0):=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubZeroTest,uS] at hh;have ⟨hh,hn⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1;simp[uL] at hn
 have hc0:w (b+1)=0:=(ubWireCopy_sat h0'.val).trans hz0;have hlp:=hL h1;simp only[nA,nS,nM,nK,r0,rS] at hlp
 have hi:∀ k ≤ W,w (b+3*k+1)=if V w k x=0 then 0 else 1:=fun k hk=>by
  induction k with
  | zero=>simpa[readNat] using hc0
  | succ k ih=>
   have ho:=ubOr_sat (hlp k (by omega)).val;simp only[r0,rS,tC,show b+2+k*3+2=b+3*(k+1)+1 by omega,show b+2+k*3-1=b+3*k+1 by omega] at ho
   rw[ho,ih (by omega)];simp only[V,readNat_succ_right];have:=Nat.two_pow_pos k;generalize w (x+k)=c;fin_cases c<;>split_ifs<;>simp_all
 have hnz:=hi W le_rfl;rw[wE (b+3*W+2) (ubNot_sat hn.val),hnz];exact ⟨rfl,by split_ifs<;>decide⟩
def ubShl1:UB (fun v=>B 2 1 v/\T 3 v) (R 0):=uMB v1 (cd v0 1 (lf v3) (lf v2+(v0-1))) (fun _ h=>by simp at h ⊢;split<;>omega)
@[simp] lemma ubShl1_len(v):ubShl1.len v=2*R 1 v:=rfl
lemma ubShl1_sat{b W x bit0}(hW:1<=W)(h:SB w b (ubShl1.code [b,W,x,bit0])):V w W (b+W)=(2*V w W x+(w bit0).val) % 2^W:=by
 have hb:∀ i<W,w (b+W+i)=if i=0 then w bit0 else w (x+(i-1)):=fun i hi=>by
  have:=uMB_sat h i hi;simp at this;by_cases h0:i=0
  · subst h0;simpa using this
  · simpa[h0,show ¬i<1 by omega] using this
 cases W with
 | zero=>omega
 | succ W=>
  dsimp only[V];rw[readNat,show w (b+(W+1))=w bit0 from by simpa using hb 0 (Nat.zero_lt_succ W)]
  have hhi:readNat w (b+(W+1)+1) W=readNat w x W:=readNat_eq_of_bits fun i hi=>by have:=hb (i+1) (by omega);simp at this;rwa[show b+(W+1)+1+i=b+(W+1)+(i+1) by omega]
  rw[hhi,readNat_succ_right,pow_succ'];have:=readNat_lt w x W;have:=(w bit0).isLt
  rw[show (w bit0).val+2*readNat w x W=2*readNat w x W+(w bit0).val by omega,show 2*(readNat w x W+(w (x+W)).val*2^W)+(w bit0).val=(2*readNat w x W+(w bit0).val)+(w (x+W)).val*(2*2^W) by ring,Nat.add_mul_mod_self_right,mE (by omega)]
def ubShr1:UB (fun v=>T 1 v/\B 3 2 v) (R 0):=uMB v2 (cd (v0+1) (lf v2) (lf v3+(v0+1)) (lf v1)) (fun _ h=>by simp at h ⊢;split<;>omega)
@[simp] lemma ubShr1_len(v):ubShr1.len v=2*R 2 v:=rfl
lemma ubShr1_sat{b z0 W x}(hz0:w z0=0)(h:SB w b (ubShr1.code [b,z0,W,x])):V w W (b+W)=V w W x/2:=by
 have hb:∀ i<W,w (b+W+i)=if i+1<W then w (x+(i+1)) else 0:=fun i hi=>by have:=uMB_sat h i hi;simp at this;by_cases hlt:i+1<W<;>simpa[hlt,hz0] using this
 cases W with
 | zero=>simp[readNat]
 | succ W=>
  dsimp only[V];rw[readNat_succ_right,show w (b+(W+1)+W)=0 from by simpa using hb W (Nat.lt_succ_self W)];simp only[Fin.val_zero,zero_mul,add_zero]
  have hlo:readNat w (b+(W+1)) W=readNat w (x+1) W:=readNat_eq_of_bits fun i hi=>by have:=hb i (by omega);simp[show i+1<W+1 by omega] at this;rwa[show x+1+i=x+(i+1) by omega]
  rw[hlo,readNat];have:=(w x).isLt;omega
def ubAdd1Bit:UB (fun v=>T 1 v/\B 3 2 v/\T 4 v) (R 0):=uS (uC (u0 ubConst0Bus (a2 v1 v2)) ubAddC (a4 v2 v3 v0 v4)) (12*v2+2)
@[simp] lemma ubAdd1Bit_len(v):ubAdd1Bit.len v=12*R 2 v+2:=rfl
lemma ubAdd1Bit_sat{b z1 W x c}(hz1:w z1=1)(h:SB w b (ubAdd1Bit.code [b,z1,W,x,c])):V w W (b+11*W+2)=(V w W x+(w c).val) % 2^W:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubAdd1Bit,uS] at hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1
 have ha:=ubAddC_sat h1.val;rw[ubConst0Bus_sat hz1 h0'.val,show b+W+10*W+2=b+11*W+2 by omega] at ha;simp only[add_zero] at ha
 rw[<-ha,Nat.add_mul_mod_self_right,mE (vLt w _ W)]
def ubConstBus:UB (T 1) (R 0):=
 let st:NE:=12*v2+2;let lp:UB (fun v=>T 1 v/\R 2 v<=R 0 v) (R 0):=uL v3 st ubAdd1Bit (a4 (lf v1) (lf v2) (lf v0+v0*lf st-lf v2) (lf v1))
 uS (uC (u0 ubConst0Bus (a2 v1 v2)) lp (a3 v1 v2 v3)) (v2+v3*st) (fun _=>by simp[lp,uL,st])
@[simp] lemma ubConstBus_len(v):ubConstBus.len v=R 2 v+R 3 v*(12*R 2 v+2):=rfl
lemma ubConstBus_sat{b z1 W k}(hz1:w z1=1)(h:SB w b (ubConstBus.code [b,z1,W,k])):V w W (b+k*(12*W+2))=k % 2^W:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubConstBus,uS] at hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1
 have hz:=ubConst0Bus_sat hz1 h0'.val;have hlp:=hL h1;simp only[nA,nS,nM,nK,r0,rS] at hlp
 have hi:∀ t ≤ k,V w W (b+t*(12*W+2))=t % 2^W:=fun t ht=>by
  induction t with
  | zero=>simpa using hz
  | succ t ih=>
   have ha:=ubAdd1Bit_sat hz1 (hlp t (by omega)).val;simp only[r0,rS,tC] at ha
   rw[show b+W+t*(12*W+2)+11*W+2=b+(t+1)*(12*W+2) by ring,show b+W+t*(12*W+2)-W=b+t*(12*W+2) by omega,ih (by omega),hz1,Fin.val_one,Nat.mod_add_mod] at ha;exact ha
 exact hi k le_rfl
def uNM{P:Env->Prop}:(xs:List NE)->(∀ v,P v->∀ x∈xs,x.val v+R 1 v<=R 0 v)->UB P (R 0)
 | [],_=>ubEmpty P (R 0)
 | x::xs,hP=>uC (uNM xs (fun v hv y hy=>hP v hv y (List.mem_cons_of_mem _ hy))) ubBitNot (a2 v1 x) (fun v hv=>by have:=hP v hv x (List.mem_cons_self ..);simp;omega)
@[simp] lemma uNM_len{P}(xs:List NE)(hP)(v):(uNM (P:=P) xs hP).len v=xs.length*R 1 v:=by induction xs with | nil=>simp[uNM,ubEmpty] | cons x xs ih=>simp[uNM,ih];ring
lemma uNM_bits{P}(xs:List NE)(hP){v:Env}(h:SB w (R 0 v) ((uNM (P:=P) xs hP).code v)):∀ (k:Nat)(hk:k<xs.length)(i:Nat),i<R 1 v->w (R 0 v+(xs.length-1-k)*R 1 v+i)=1-w (xs[k].val v+i):=by
 induction xs with
 | nil=>intro _ hk;simp at hk
 | cons x xs ih=>
  dsimp only[uNM] at h;have ⟨h1,h2⟩:=unCv h;rw[uNM_len] at h2;have hr:=ih _ h1;have hbn:=ubBitNot_bits h2
  intro k hk i hi;cases k with | zero=>simpa using hbn i hi | succ k=>simpa only[List.length_cons,List.getElem_cons_succ,show xs.length+1-1-(k+1)=xs.length-1-k by omega] using hr k (by simpa using hk) i hi
def ubPackList{P:Env->Prop}(xs:List NE)(hP:∀ v,P v->∀ x∈xs,x.val v+R 1 v<=R 0 v:=by intro _ h;simp at h ⊢;omega):UB P (R 0):=
 uS (uC (uNM xs.reverse (fun v hv y hy=>hP v hv y (List.mem_reverse.mp hy))) ubBitNot (a2 (kc xs.length*v1) v0)) (kc (2*xs.length)*v1) (fun v=>by simp;ring)
@[simp] lemma ubPackList_len{P}(xs:List NE)(hP)(v):(ubPackList (P:=P) xs hP).len v=2*xs.length*R 1 v:=rfl
lemma ubPackList_sat{P}(xs:List NE)(hP){b:Nat}{v:Env}(h:SB w b ((ubPackList (P:=P) xs hP).code (b::v))):∀ (k:Nat)(hk:k<xs.length),V w (R 0 v) (b+(xs.length+k)*R 0 v)=V w (R 0 v) (xs[k].val (b::v)):=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubPackList,uS] at hh;have ⟨h1,h2⟩:=hs hh
 have hb1:=uNM_bits xs.reverse _ (v:=b::v) h1.val;simp only[uNM_len,List.length_reverse,nM,r0,rS] at hb1 h2;have hb2:=ubBitNot_bits h2.val;intro k hk;refine readNat_eq_of_bits fun i hi=>?_
 have hA:=hb1 (xs.length-1-k) (by omega) i hi;have hB:=hb2 (k*R 0 v+i) (by nlinarith)
 simp only[show xs.length-1-(xs.length-1-k)=k by omega,List.getElem_reverse] at hA
 rw[show b+xs.length*R 0 v+(k*R 0 v+i)=b+(xs.length+k)*R 0 v+i by ring,show b+(k*R 0 v+i)=b+k*R 0 v+i by ring] at hB
 rw[hB,hA];generalize w (xs[k].val (b::v)+i)=u;fin_cases u<;>decide
lemma pkA{P}{xs:List NE}{hP b v}(k a:Nat)(h:HB w b ((ubPackList (P:=P) xs hP).code (b::v)))(hk:k<xs.length:=by decide)(e:b+(xs.length+k)*R 0 v=a:=by simp;try omega):V w (R 0 v) a=V w (R 0 v) (xs[k].val (b::v)):=e▸ubPackList_sat xs hP h.val k hk
def pk2:=ubPackList (P:=fun v=>B 2 1 v/\B 3 1 v) [v2,v3]
@[simp] lemma pk2_len(v):pk2.len v=4*R 1 v:=rfl
def uML{P:Env->Prop}:(ms:List (NE×NE×NE))->(∀ v,P v->∀ m∈ms,m.1.val v<R 0 v/\m.2.1.val v+R 1 v<=R 0 v/\m.2.2.val v+R 1 v<=R 0 v)->UB P (R 0)
 | [],_=>ubEmpty P (R 0)
 | m::ms,hP=>uC (uML ms (fun v hv y hy=>hP v hv y (List.mem_cons_of_mem _ hy))) ubMux (a4 v1 m.1 m.2.1 m.2.2) (fun v hv=>by have:=hP v hv m (List.mem_cons_self ..);simp;omega)
@[simp] lemma uML_len{P}(ms:List (NE×NE×NE))(hP)(v):(uML (P:=P) ms hP).len v=6*ms.length*R 1 v:=by induction ms with | nil=>simp[uML,ubEmpty] | cons m ms ih=>simp[uML,ih];ring
lemma uML_sat{P}(ms:List (NE×NE×NE))(hP){v:Env}(h:SB w (R 0 v) ((uML (P:=P) ms hP).code v)):
    ∀ (k:Nat)(hk:k<ms.length),V w (R 1 v) (R 0 v+(6*(ms.length-1-k)+5)*R 1 v)=if w (ms[k].1.val v)=1 then V w (R 1 v) (ms[k].2.1.val v) else V w (R 1 v) (ms[k].2.2.val v):=by
 induction ms with
 | nil=>intro _ hk;simp at hk
 | cons m ms ih=>
  dsimp only[uML] at h;have ⟨h1,h2⟩:=unCv h;rw[uML_len] at h2;have hr:=ih _ h1;have hm:=ubMux_sat h2
  intro k hk;cases k with
  | zero=>simpa using rE (R 0 v+(6*ms.length+5)*R 1 v) hm (by ring)
  | succ k=>simpa only[List.length_cons,List.getElem_cons_succ,show ms.length+1-1-(k+1)=ms.length-1-k by omega] using hr k (by simpa using hk)
def uMP{P:Env->Prop}(ms:List (NE×NE×NE))(hP:∀ v,P v->∀ m∈ms,m.1.val v<R 0 v/\m.2.1.val v+R 1 v<=R 0 v/\m.2.2.val v+R 1 v<=R 0 v:=by intro _ h;simp at h ⊢;omega):UB P (R 0):=
 let outs:=(List.range ms.length).map fun k=>v0-kc (6*(ms.length-k)-5)*v1
 uS (uC (uML ms.reverse (fun v hv y hy=>hP v hv y (List.mem_reverse.mp hy)))
   (ubPackList (P:=fun v=>6*ms.length*R 1 v<=R 0 v) outs (fun v hv x hx=>by
    rcases List.mem_map.mp hx with ⟨k,hk,rfl⟩;have hk':=List.mem_range.mp hk;simp only[nS,nM]
    have m1:=Nat.mul_le_mul_right (R 1 v) (show 1<=6*(ms.length-k)-5 by omega);have m2:=Nat.mul_le_mul_right (R 1 v) (show 6*(ms.length-k)-5<=6*ms.length by omega);simp only[one_mul] at m1;omega))
   (a1 v1)) (kc (8*ms.length)*v1) (fun v=>by simp[outs];ring)
@[simp] lemma uMP_len{P}(ms:List (NE×NE×NE))(hP)(v):(uMP (P:=P) ms hP).len v=8*ms.length*R 1 v:=rfl
lemma uMP_sat{P}(ms:List (NE×NE×NE))(hP){b:Nat}{v:Env}(h:SB w b ((uMP (P:=P) ms hP).code (b::v))):
    ∀ (k:Nat)(hk:k<ms.length),V w (R 0 v) (b+(7*ms.length+k)*R 0 v)=if w (ms[k].1.val (b::v))=1 then V w (R 0 v) (ms[k].2.1.val (b::v)) else V w (R 0 v) (ms[k].2.2.val (b::v)):=by
 have hh:HB w b _:=⟨h⟩;dsimp only[uMP,uS] at hh;have ⟨h1,h2⟩:=hs hh;simp only[uML_len,List.length_reverse,rS] at h2
 have hm:=uML_sat ms.reverse _ (v:=b::v) h1.val;have hp:=ubPackList_sat _ _ h2.val
 intro k hk;have hp':=hp k (by simp[hk]);simp only[List.length_map,List.length_range,List.getElem_map,List.getElem_range,nS,nM,r0,rS] at hp'
 have hm':=hm (ms.length-1-k) (by simp;omega);simp only[List.length_reverse,show ms.length-1-(ms.length-1-k)=k by omega,List.getElem_reverse,r0,rS] at hm'
 rw[show b+6*ms.length*R 0 v+(ms.length+k)*R 0 v=b+(7*ms.length+k)*R 0 v by ring] at hp'
 have heq:b+6*ms.length*R 0 v-(6*(ms.length-k)-5)*R 0 v=b+(6*k+5)*R 0 v:=by rw[<-show 6*(ms.length-k)-5+(6*k+5)=6*ms.length by omega,add_mul];omega
 rwa[heq,hm'] at hp'
lemma mpA{P}{ms:List (NE×NE×NE)}{hP b v}(k a:Nat)(h:HB w b ((uMP (P:=P) ms hP).code (b::v)))(hk:k<ms.length:=by decide)(e:b+(7*ms.length+k)*R 0 v=a:=by simp;try omega):
    V w (R 0 v) a=if w (ms[k].1.val (b::v))=1 then V w (R 0 v) (ms[k].2.1.val (b::v)) else V w (R 0 v) (ms[k].2.2.val (b::v)):=e▸uMP_sat ms hP h.val k hk
def uAC(isMod:Bool):UB P33 (R 0):=uS (uC (uC (u0 ubAdd (a4 v1 v3 v4 v5)) ubSub (a4 v2 v3 (v0+10*v3+2) v6)) ubMux (a4 v3 (v0+21*v3+3) (if isMod then v0+22*v3+4 else v6) (v0+10*v3+2)) (fun _ h=>by cases isMod<;>simp at h ⊢<;>omega)) (29*v3+4)
lemma uAC_sat{b z0 z1 W x y M}(isMod:Bool)(hz0:w z0=0)(hz1:w z1=1)(hsum:V w W x+V w W y<2^W)(h:SB w b ((uAC isMod).code [b,z0,z1,W,x,y,M])):
    V w W (b+28*W+4)=if V w W M<=V w W x+V w W y then (if isMod then V w W x+V w W y-V w W M else V w W M) else V w W x+V w W y:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[uAC,uS] at hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2
 have ha:=(ubAdd_sat hz0 h0'.val).1;rw[mE hsum] at ha
 have ⟨hg,hd⟩:=ubSub_sat hz1 h1.val;have hg:=wE (b+21*W+3) hg;rw[ha] at hg hd
 have hm:=rE (b+28*W+4) (ubMux_sat h2.val);cases isMod<;>by_cases hl:V w W M<=V w W x+V w W y<;>simp[hm,hg,hl,ha];exact rE (b+22*W+4) (hd hl)
def ubModAdd:UB P33 (R 0):=uAC true
@[simp] lemma ubModAdd_len(v):ubModAdd.len v=29*R 3 v+4:=rfl
lemma ubModAdd_sat{b z0 z1 W x y X}(hz0:w z0=0)(hz1:w z1=1)(hx:V w W x<V w W X)(hy:V w W y<V w W X)(hX:2*V w W X<=2^W)(h:SB w b (ubModAdd.code [b,z0,z1,W,x,y,X])):V w W (b+28*W+4)=(V w W x+V w W y) % V w W X:=by
 rw[uAC_sat true hz0 hz1 (by omega) h];simp only[↓reduceIte];split_ifs with hl
 · rw[Nat.mod_eq_sub_mod hl,mE (by omega)]
 · exact (mE (by omega)).symm
def ubSatAdd:UB P33 (R 0):=uAC false
@[simp] lemma ubSatAdd_len(v):ubSatAdd.len v=29*R 3 v+4:=rfl
lemma ubSatAdd_sat{b z0 z1 W u y cap}(hz0:w z0=0)(hz1:w z1=1)(hsum:V w W u+V w W y<2^W)(h:SB w b (ubSatAdd.code [b,z0,z1,W,u,y,cap])):V w W (b+28*W+4)=min (V w W u+V w W y) (V w W cap):=by
 rw[uAC_sat false hz0 hz1 hsum h];simp only[Bool.false_eq_true,↓reduceIte,mD];split_ifs<;>omega
def ubModSub:UB P33 (R 0):=uS (uC (uC (uC (u0 ubSub (a4 v2 v3 v4 v5)) ubAdd (a4 v1 v3 v4 v6)) ubSub (a4 v2 v3 (v0+22*v3+4) v5)) ubMux (a4 v3 (v0+10*v3+1) (v0+11*v3+2) (v0+34*v3+6))) (41*v3+6)
@[simp] lemma ubModSub_len(v):ubModSub.len v=41*R 3 v+6:=rfl
lemma ubModSub_sat{b z0 z1 W x y X}(hz0:w z0=0)(hz1:w z1=1)(hx:V w W x<V w W X)(hy:V w W y<V w W X)(hX:2*V w W X<=2^W)(h:SB w b (ubModSub.code [b,z0,z1,W,x,y,X])):
    V w W (b+40*W+6)=if V w W y<=V w W x then V w W x-V w W y else V w W x+V w W X-V w W y:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubModSub,uS] at hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3
 have ⟨hg,d1⟩:=ubSub_sat hz1 h0'.val;have ha:=rE (b+22*W+4) (ubAdd_sat hz0 h1.val).1;rw[mE (by omega)] at ha
 have d2:=(ubSub_sat hz1 h2.val).2;rw[ha] at d2;have hm:=rE (b+40*W+6) (ubMux_sat h3.val)
 by_cases hl:V w W y<=V w W x<;>simp[hm,hg,hl]
 · exact d1 hl
 · exact rE (b+34*W+6) (d2 (by omega))
def uFS(op:UB P33 (R 0))(oE:NE->NE)(oL:Nat->Nat)(hE:∀ x v,(oE x).val v=oL (x.val v))(hL':∀ v,op.len v=oL (R 3 v))(hLo:∀ W,W<=oL W):UB (fun v=>P33 v/\T 7 v) (R 0):=
 uS (uC (uC (u0 op (a6 v1 v2 v3 v6 v6 v5)) op (a6 v1 v2 v3 (v0+oE v3-v3) v4 v5) (fun v h=>by simp[hL',hE] at h ⊢;have:=hLo (R 3 v);omega))
   ubMux (a4 v3 v7 (v0+2*oE v3-v3) (v0+oE v3-v3)) (fun v h=>by simp[hL',hE] at h ⊢;have:=hLo (R 3 v);omega)) (2*oE v3+6*v3) (fun _=>by simp[hL',hE];omega)
def uFL(op:UB P33 (R 0))(oE:NE->NE)(oL:Nat->Nat)(hE:∀ x v,(oE x).val v=oL (x.val v))(hL':∀ v,op.len v=oL (R 3 v))(hLo:∀ W,W<=oL W):UB (fun v=>R 3 v<=R 0 v/\P33 v) (R 0):=
 let st:NE:=2*oE v3+6*v3;uL v3 st (uFS op oE oL hE hL' hLo) (a7 (lf v1) (lf v2) (lf v3) (lf v4) (lf v6) (lf v0+v0*lf st-lf v3) (lf v5+(lf v3-1-v0))) (fun _ h=>by simp[st] at h ⊢;omega) (fun _ _ _=>by simp[uFS,st,hE])
lemma uFL_sat{op:UB P33 (R 0)}{oE:NE->NE}{oL:Nat->Nat}{hE hL' hLo}{b0 z0 z1 W x y M:Nat}(Inv:Nat->Prop)(f:Nat->Nat->Nat)(g:Nat->Nat)
    (hop:∀ b' u t,Inv (V w W u)->Inv (V w W t)->HB w b' (op.code [b',z0,z1,W,u,t,M])->V w W (b'+oL W-W)=f (V w W u) (V w W t))
    (hinit:V w W b0=g 0)(hIx:Inv (V w W x))(hIg:∀ m,Inv (g m))(hIf:∀ a b,Inv a->Inv b->Inv (f a b))
    (hstep:∀ m d,d<=1->(if d=1 then f (f (g m) (g m)) (V w W x) else f (g m) (g m))=g (2*m+d))
    (h:HB w (b0+W) ((uFL op oE oL hE hL' hLo).code [b0+W,z0,z1,W,x,y,M])):V w W (b0+W*(2*oL W+6*W))=g (V w W y):=by
 dsimp only[uFL] at h;have hlp:=hL h;simp only[nA,nS,nM,nK,r0,rS,hE] at hlp
 have hi:∀ t ≤ W,V w W (b0+t*(2*oL W+6*W))=g (V w W y/2^(W-t)):=fun t ht=>by
  induction t with
  | zero=>simp[hinit,Nat.div_eq_of_lt (vLt w y W)]
  | succ t ih=>
   have hp:=ih (by omega);have ht':=hlp t (by omega);simp only[r0,rS,tC] at ht';dsimp only[uFS,uS] at ht'
   have ⟨ht',h2⟩:=hs ht';have ⟨h0',h1⟩:=h0c ht';simp only[uC_len,u0_len,hL',hE,nA,nS,nM,nK,r0,rS] at h0' h1 h2
   set ps:=b0+W+t*(2*oL W+6*W);rw[show ps-W=b0+t*(2*oL W+6*W) by dsimp[ps];omega] at h0'
   have hd:=hop _ _ _ (by rw[hp];exact hIg _) (by rw[hp];exact hIg _) h0'
   have hda:=rE (ps+2*oL W-W) (hop _ _ _ (by rw[hd];exact hIf _ _ (by rw[hp];exact hIg _) (by rw[hp];exact hIg _)) hIx h1) (by have:=hLo W;omega)
   have hm:=rE (b0+(t+1)*(2*oL W+6*W)) (ubMux_sat h2.val) (by dsimp[ps];ring)
   rw[hm,hda,hd,hp,dPs (by omega),readNat_bit w y W (W-1-t) (by omega)]
   have hs:=hstep (V w W y/2^(W-t)) (w (y+(W-1-t))).val (by have:=(w (y+(W-1-t))).isLt;omega)
   generalize w (y+(W-1-t))=c at hs ⊢;fin_cases c<;>simpa using hs
 simpa using hi W le_rfl
def uA3:UB P33 (R 0):=uS (u0 ubAdd (a4 v1 v3 v4 v5)) (11*v3+2) (fun _=>rfl)
lemma uA3_len(v):uA3.len v=11*R 3 v+2:=rfl
def ubMul:UB P32 (R 0):=uS (uC (u0 ubConst0Bus (a2 v2 v3)) (uFL uA3 (fun w=>11*w+2) (fun W=>11*W+2) (fun _ _=>rfl) uA3_len (fun _=>by omega)) (a6 v1 v2 v3 v4 v5 v4)) (v3+v3*(28*v3+4)) (fun _=>by dsimp[uFL,uL];ring)
@[simp] lemma ubMul_len(v):ubMul.len v=R 3 v+R 3 v*(28*R 3 v+4):=rfl
lemma ubMul_sat{b z0 z1 W x y}(hz0:w z0=0)(hz1:w z1=1)(h:SB w b (ubMul.code [b,z0,z1,W,x,y])):V w W (b+W*(28*W+4))=(V w W x*V w W y) % 2^W:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubMul,uS] at hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1
 exact rE (b+W*(28*W+4)) (uFL_sat (b0:=b) (fun _=>True) (fun a c=>(a+c) % 2^W) (fun m=>(V w W x*m) % 2^W)
  (fun b' u t _ _ ho=>rE (b'+(11*W+2)-W) (ubAdd_sat hz0 (h0 (by dsimp only[uA3,uS] at ho;exact ho)).val).1) (by simpa using ubConst0Bus_sat hz1 h0'.val) trivial (fun _=>trivial) (fun _ _ _ _=>trivial)
  (fun m d hd=>by
    rcases (show d=0\/d=1 by omega) with rfl|rfl
    · simp only[show (0:Nat)≠1 by decide,↓reduceIte,add_zero,Nat.mod_add_mod,Nat.add_mod_mod];congr 1;ring
    · simp only[↓reduceIte,Nat.mod_add_mod,Nat.add_mod_mod];congr 1;ring) h1) (by ring)
def eMm(w:NE):NE:=w+w*(64*w+8)
def mmL(W:Nat):Nat:=W+W*(64*W+8)
@[simp] lemma vMm(w v):(eMm w).val v=mmL (w.val v):=rfl
def ubModMul:UB P33 (R 0):=uS (uC (u0 ubConst0Bus (a2 v2 v3)) (uFL ubModAdd (fun w=>29*w+4) (fun W=>29*W+4) (fun _ _=>rfl) ubModAdd_len (fun _=>by omega)) (a6 v1 v2 v3 v4 v5 v6)) (eMm v3) (fun _=>by dsimp[uFL,uL,mmL];ring)
@[simp] lemma ubModMul_len(v):ubModMul.len v=mmL (R 3 v):=rfl
theorem ubModMul_sat{b z0 z1 W x y X}(hz0:w z0=0)(hz1:w z1=1)(hx:V w W x<V w W X)(hX:2*V w W X<=2^W)(h:SB w b (ubModMul.code [b,z0,z1,W,x,y,X])):V w W (b+W*(64*W+8))=(V w W x*V w W y) % V w W X:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubModMul,uS] at hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1
 exact rE (b+W*(64*W+8)) (uFL_sat (b0:=b) (·<V w W X) (fun a c=>(a+c) % V w W X) (fun m=>(V w W x*m) % V w W X)
  (fun b' u t hu ht ho=>rE (b'+(29*W+4)-W) (ubModAdd_sat hz0 hz1 hu ht hX ho.val)) (by simpa using ubConst0Bus_sat hz1 h0'.val) hx (fun _=>mL _ (by omega)) (fun _ _ _ _=>mL _ (by omega))
  (fun m d hd=>by
    rcases (show d=0\/d=1 by omega) with rfl|rfl
    · simp only[show (0:Nat)≠1 by decide,↓reduceIte,add_zero,Nat.mod_add_mod,Nat.add_mod_mod];congr 1;ring
    · simp only[↓reduceIte,Nat.mod_add_mod,Nat.add_mod_mod];congr 1;ring) h1) (by ring)
def ubCtrlModMul:UB (fun v=>P2 v/\T 4 v/\B 5 3 v/\B 6 3 v/\B 7 3 v) (R 0):=
 uS (uC (uC (uC (u0 ubModMul (a6 v1 v2 v3 v5 v6 v7)) ubLt (a4 v2 v3 v6 v7)) ubAnd (a2 v4 (v0+eMm v3+12*v3+2))) ubMux (a4 v3 (v0+eMm v3+12*v3+4) (v0+eMm v3-v3) v6) (fun _ h=>by simp[mmL] at h ⊢;omega)) (eMm v3+(18*v3+5))
@[simp] lemma ubCtrlModMul_len(v):ubCtrlModMul.len v=mmL (R 3 v)+(18*R 3 v+5):=rfl
lemma ubCtrlModMul_sat{b z0 z1 W c m z X}(hz0:w z0=0)(hz1:w z1=1)(hm:V w W m<V w W X)(hX:2*V w W X<=2^W)(h:SB w b (ubCtrlModMul.code [b,z0,z1,W,c,m,z,X])):
    V w W (b+mmL W+17*W+5)=if w c=1/\V w W z<V w W X then (V w W m*V w W z) % V w W X else V w W z:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubCtrlModMul,uS] at hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3
 rw[rE (b+mmL W+17*W+5) (ubMux_sat h3.val),wE (b+mmL W+12*W+4) (ubAnd_sat h2.val),ubLt_sat hz1 h1.val,rE (b+mmL W-W) (ubModMul_sat hz0 hz1 hm hX h0'.val) (by dsimp[mmL];omega)]
 generalize w c=k;fin_cases k<;>split_ifs<;>simp_all
def eDm(w:NE):NE:=2*w+w*(26*w+2)
def dmL(W:Nat):Nat:=2*W+W*(26*W+2)
@[simp] lemma vDm(w v):(eDm w).val v=dmL (w.val v):=rfl
def uDS:UB (fun v=>T 1 v/\B 3 2 v/\B 4 2 v/\B 5 2 v/\T 6 v) (R 0):=
 uS (uC (uC (uC (uC (u0 ubShl1 (a3 v2 v5 v6)) ubSub (a4 v1 v2 (v0+v2) v3)) ubShl1 (a3 v2 v4 (v0+12*v2+1))) ubMux (a4 v2 (v0+12*v2+1) (v0+13*v2+2) (v0+v2))) pk2 (a3 v2 (v0+15*v2+2) (v0+21*v2+2))) (26*v2+2)
@[simp] lemma uDS_len(v):uDS.len v=26*R 2 v+2:=rfl
lemma uDS_sat{b z1 W y quot rem bit}(hz1:w z1=1)(hW:1<=W)(hrem:2*V w W rem+(w bit).val<2^W)(h:HB w b (uDS.code [b,z1,W,y,quot,rem,bit])):
    let r1:=2*V w W rem+(w bit).val
    V w W (b+24*W+2)=(2*V w W quot+if V w W y<=r1 then 1 else 0) % 2^W/\V w W (b+25*W+2)=if V w W y<=r1 then r1-V w W y else r1:=by
 dsimp only[uDS,uS] at h;have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3 h4
 have hr1:=ubShl1_sat hW h0'.val;rw[mE hrem] at hr1
 have ⟨hg,hd⟩:=ubSub_sat hz1 h1.val;have hg:=wE (b+12*W+1) hg;rw[hr1] at hg hd
 have hq':=rE (b+15*W+2) (ubShl1_sat hW h2.val);have hr':=rE (b+21*W+2) (ubMux_sat h3.val)
 have p0:=pkA 0 (b+24*W+2) h4;have p1:=pkA 1 (b+25*W+2) h4;simp at p0 p1
 by_cases hl:V w W y<=2*V w W rem+(w bit).val<;>simp[p0,p1,hq',hr',hg,hl]
 · exact rE (b+13*W+2) (hd hl)
 · exact hr1
def ubDivMod:UB Q12 (R 0):=
 let st:NE:=26*v2+2;let lp:UB (fun v=>T 1 v/\2*R 2 v<=R 0 v/\B 3 2 v/\B 4 2 v) (R 0):=uL v2 st uDS (a6 (lf v1) (lf v2) (lf v4) (lf v0+v0*lf st-2*lf v2) (lf v0+v0*lf st-lf v2) (lf v3+(lf v2-1-v0))) (fun _ h=>by simp[st] at h ⊢;omega)
 uS (uC (uC (u0 ubConst0Bus (a2 v1 v2)) ubConst0Bus (a2 v1 v2)) lp (a4 v1 v2 v3 v4)) (eDm v2) (fun _=>by simp[lp,uL,st,dmL];omega)
@[simp] lemma ubDivMod_len(v):ubDivMod.len v=dmL (R 2 v):=rfl
theorem ubDivMod_sat{b z1 W x y}(hz1:w z1=1)(hy0:0<V w W y)(hy:2*V w W y<=2^W)(h:SB w b (ubDivMod.code [b,z1,W,x,y])):
    V w W (b+W*(26*W+2))=V w W x/V w W y/\V w W (b+W*(26*W+2)+W)=V w W x % V w W y:=by
 have hW:1<=W:=by by_contra h0;have:W=0:=(by omega);subst this;simp[readNat] at hy0
 have hh:HB w b _:=⟨h⟩;dsimp only[ubDivMod,uS] at hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2
 have hz0:=ubConst0Bus_sat hz1 h0'.val;have hz1':=ubConst0Bus_sat hz1 h1.val;have hlp:=hL h2;simp only[nA,nS,nM,nK,r0,rS] at hlp
 have hi:∀ t ≤ W,V w W (b+t*(26*W+2))=(V w W x/2^(W-t))/V w W y/\V w W (b+t*(26*W+2)+W)=(V w W x/2^(W-t)) % V w W y:=fun t ht=>by
  induction t with
  | zero=>simp[hz0,hz1',Nat.div_eq_of_lt (vLt w x W)]
  | succ t ih=>
   have ⟨hq,hr⟩:=ih (by omega);have:V w W (b+t*(26*W+2)+W)<V w W y:=by rw[hr];exact mL _ hy0
   have hbt:=(w (x+(W-1-t))).isLt;have ht':=hlp t (by omega);simp only[r0,rS,tC] at ht'
   rw[show b+(W+W)+t*(26*W+2)-2*W=b+t*(26*W+2) by omega,show b+(W+W)+t*(26*W+2)-W=b+t*(26*W+2)+W by omega] at ht'
   have hs:=uDS_sat hz1 hW (by omega) ht';have hq':=rE (b+(t+1)*(26*W+2)) hs.1 (by ring);have hr':=rE (b+(t+1)*(26*W+2)+W) hs.2 (by ring)
   rw[hq,hr] at hq';rw[hr] at hr';set p:=V w W x/2^(W-t);set d:=(w (x+(W-1-t))).val;set yv:=V w W y
   have hn:V w W x/2^(W-(t+1))=2*p+d:=by rw[dPs (by omega),readNat_bit w x W (W-1-t) (by omega)]
   have hpl:2*p+d<2^W:=by rw[<-hn];exact lt_of_le_of_lt (Nat.div_le_self _ _) (vLt w x W)
   have hdm:=Nat.div_add_mod p yv;have hr1:2*(p % yv)+d<2*yv:=by have:=mL p hy0;omega
   rw[hn,hq',hr'];set bit:=if yv<=2*(p % yv)+d then 1 else 0
   have hql:2*(p/yv)+bit<2^W:=(by dsimp[bit];split_ifs<;>nlinarith);have hrl:2*(p % yv)+d-bit*yv<yv:=(by dsimp[bit];split_ifs<;>omega)
   have heq:2*p+d=yv*(2*(p/yv)+bit)+(2*(p % yv)+d-bit*yv):=(by rw[mul_add,show yv*(2*(p/yv))=2*(yv*(p/yv)) by ring];dsimp[bit];split_ifs<;>omega)
   rw[mE hql,show (if yv<=2*(p % yv)+d then 2*(p % yv)+d-yv else 2*(p % yv)+d)=2*(p % yv)+d-bit*yv by dsimp[bit];split_ifs<;>omega,heq,Nat.mul_add_div hy0,Nat.div_eq_of_lt hrl,add_zero,Nat.mul_add_mod,mE hrl];exact ⟨rfl,rfl⟩
 simpa using hi W le_rfl
def eMp(w:NE):NE:=eDm w+w+w*(2*eMm w+6*w)
def mpL(W:Nat):Nat:=dmL W+W+W*(2*mmL W+6*W)
@[simp] lemma vMp(w v):(eMp w).val v=mpL (w.val v):=rfl
def ubModPow:UB P33 (R 0):=
 uS (uC (uC (u0 ubDivMod (a4 v2 v3 v4 v6)) ubPow2Bus (a4 v1 v2 v3 0))
   (uFL ubModMul eMm mmL vMm ubModMul_len (fun _=>by dsimp[mmL];omega)) (a6 v1 v2 v3 (v0+eDm v3-v3) v5 v6) (fun _ h=>by simp[dmL] at h ⊢;omega)) (eMp v3) (fun _=>by simp[uFL,uL,mpL])
@[simp] lemma ubModPow_len(v):ubModPow.len v=mpL (R 3 v):=rfl
theorem ubModPow_sat{b z0 z1 W x e X}(hz0:w z0=0)(hz1:w z1=1)(hX1:1<V w W X)(hX:2*V w W X<=2^W)(h:SB w b (ubModPow.code [b,z0,z1,W,x,e,X])):
    V w W (b+dmL W+W*(2*mmL W+6*W))=V w W x^V w W e % V w W X:=by
 have hW:=wP hX1;have hh:HB w b _:=⟨h⟩;dsimp only[ubModPow,uS] at hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2
 have hxR:=rE (b+dmL W-W) (ubDivMod_sat hz1 (by omega) hX h0'.val).2 (by dsimp[dmL];omega)
 have h1b:=ubPow2Bus_sat hz0 hz1 h1.val;simp[show 0<W by omega] at h1b
 exact uFL_sat (b0:=b+dmL W) (·<V w W X) (fun a c=>(a*c) % V w W X) (fun m=>V w W x^m % V w W X)
  (fun b' u t hu _ ho=>rE (b'+mmL W-W) (ubModMul_sat hz0 hz1 hu hX ho.val) (by dsimp[mmL];omega))
  (by simp[h1b,mE hX1]) (by rw[hxR];exact mL _ (by omega)) (fun _=>mL _ (by omega)) (fun _ _ _ _=>mL _ (by omega))
  (fun m d hd=>by
    rcases (show d=0\/d=1 by omega) with rfl|rfl
    · simp[pow_mul',Nat.mul_mod,Nat.pow_mod,sq]
    · simp[pow_succ,pow_mul',hxR,Nat.mul_mod,Nat.pow_mod]) (by rwa[show b+(dmL W+W)=b+dmL W+W by omega] at h2)
def egS(w:NE):NE:=76*w+9+2*eDm w+eMm w
def gsL(W:Nat):Nat:=76*W+9+2*dmL W+mmL W
@[simp] lemma vgS(w v):(egS w).val v=gsL (w.val v):=rfl
def eGcd(w:NE):NE:=eDm w+10*w+2*w*egS w
def gcdL(W:Nat):Nat:=dmL W+10*W+2*W*gsL W
@[simp] lemma vGcd(w v):(eGcd w).val v=gcdL (w.val v):=rfl
def uGS:UB P35 (R 0):=
 let b2:=v0+3*v3+3+eDm v3;let b3:=b2+eDm v3;let b4:=b3+eMm v3;let b5:=b4+41*v3+6
 let mp:=uMP (P:=fun v=>T 2 v/\B 3 1 v/\B 4 1 v/\B 5 1 v/\B 6 1 v/\B 7 1 v/\B 8 1 v) [(v2,v4,v3),(v2,v7,v4),(v2,v6,v5),(v2,v8,v6)]
 uS (uC (uC (uC (uC (uC (u0 ubZeroTest (a3 v1 v3 v6)) ubDivMod (a4 v2 v3 v5 v6))
   ubDivMod (a4 v2 v3 (b2-2*v3) v4) (fun _ h=>by simp[b2,dmL] at h ⊢;omega))
   ubModMul (a6 v1 v2 v3 v8 (b3-v3) v4) (fun _ h=>by simp[b3,b2,dmL] at h ⊢;omega))
   ubModSub (a6 v1 v2 v3 v7 (b4-v3) v4) (fun _ h=>by simp[b4,b3,b2,mmL] at h ⊢;omega))
   mp (a8 v3 (v0+3*v3+1) v5 v6 v7 v8 (b2-v3) (b5-v3)) (fun _ h=>by simp[b5,b4,b3,b2,dmL] at h ⊢;omega)) (egS v3) (fun _=>by simp[mp,gsL];omega)
@[simp] lemma uGS_len(v):uGS.len v=gsL (R 3 v):=rfl
lemma gcdI{X A r0 r1 t0 t1:Nat}(hX1:1<X)(ht0:t0<X)(hm0:(t0*A) % X=r0 % X)(hm1:(t1*A) % X=r1 % X):
    let q:=r0/r1;let qt:=(t1*(q % X)) % X;let t2:=if qt<=t0 then t0-qt else t0+X-qt;t2<X/\(t2*A) % X=(r0 % r1) % X:=by
 dsimp only;set q:=r0/r1;set qt:=(t1*(q % X)) % X;have:=mL (t1*(q % X)) (show 0<X by omega);set t2:=if qt<=t0 then t0-qt else t0+X-qt
 refine ⟨by dsimp[t2];split_ifs<;>omega,?_⟩
 have hsum:(t2+qt) % X=t0 % X:=by
  dsimp[t2];split_ifs with h
  · rw[Nat.sub_add_cancel h]
  · rw[show t0+X-qt+qt=t0+X by omega,Nat.add_mod_right]
 have h1:(t2*A+t1*q*A) % X=(t0*A) % X:=by
  have hq:(qt*A) % X=(t1*q*A) % X:=by dsimp[qt];rw[Nat.mul_mod,Nat.mod_mod,Nat.mul_mod t1 (q % X) X,Nat.mod_mod,<-Nat.mul_mod t1 q X,<-Nat.mul_mod]
  rw[<-Nat.add_mod_mod,<-hq,Nat.add_mod_mod,<-add_mul,Nat.mul_mod,hsum,<-Nat.mul_mod]
 have h2:(r0 % r1+t1*q*A) % X=(t0*A) % X:=by rw[<-Nat.add_mod_mod,show (t1*q*A) % X=(q*r1) % X by rw[show t1*q*A=q*(t1*A) by ring,Nat.mul_mod,hm1,<-Nat.mul_mod],Nat.add_mod_mod,add_comm,mul_comm,Nat.div_add_mod,hm0]
 exact Nat.ModEq.add_right_cancel' (t1*q*A) (h1.trans h2.symm)
lemma uGS_sat{b z0 z1 W X r0 r1 t0 t1 A}(hz0:w z0=0)(hz1:w z1=1)(hX1:1<V w W X)(hX:2*V w W X<=2^W)
    (hr1:V w W r1<V w W X)(ht0:V w W t0<V w W X)(ht1:V w W t1<V w W X)
    (hm0:(V w W t0*A) % V w W X=V w W r0 % V w W X)(hm1:(V w W t1*A) % V w W X=V w W r1 % V w W X)
    (h:HB w b (uGS.code [b,z0,z1,W,X,r0,r1,t0,t1])):
    let e:=b+gsL W-4*W
    V w W e=(if V w W r1=0 then V w W r0 else V w W r1)/\V w W (e+W)=(if V w W r1=0 then 0 else V w W r0 % V w W r1)/\V w W (e+2*W)<V w W X/\V w W (e+3*W)<V w W X/\(V w W (e+2*W)*A) % V w W X=V w W e % V w W X/\(V w W (e+3*W)*A) % V w W X=V w W (e+W) % V w W X:=by
 dsimp only[uGS,uS] at h;have ⟨h,h5⟩:=hs h;have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3 h4 h5
 have hnz:=(ubZeroTest_sat hz0 h0'.val).1;set e:=b+gsL W-4*W
 have m0:=mpA 0 e h5 (e:=by simp[e,gsL];omega);have m1:=mpA 1 (e+W) h5 (e:=by simp[e,gsL];omega)
 have m2:=mpA 2 (e+2*W) h5 (e:=by simp[e,gsL];omega);have m3:=mpA 3 (e+3*W) h5 (e:=by simp[e,gsL];omega);simp at m0 m1 m2 m3
 by_cases hzr:V w W r1=0
 · simp[hzr,hnz] at m0 m1 m2 m3 ⊢;rw[m0,m1,m2,m3];exact ⟨rfl,rfl,ht0,ht1,hm0,by simpa[hzr] using hm1⟩
 · have ⟨hq,hr2⟩:=ubDivMod_sat hz1 (by omega) (by omega) h1.val
   have hq:=rE (b+3*W+3+dmL W-2*W) hq (by dsimp[dmL];omega);have hr2:=rE (b+3*W+3+dmL W-W) hr2 (by dsimp[dmL];omega)
   have hqR:=rE (b+3*W+3+dmL W+dmL W-W) (ubDivMod_sat hz1 (by omega) hX h2.val).2 (by dsimp[dmL];omega);rw[hq] at hqR
   have hqt:=rE (b+3*W+3+dmL W+dmL W+mmL W-W) (ubModMul_sat hz0 hz1 ht1 hX h3.val) (by dsimp[mmL];omega);rw[hqR] at hqt
   have ht2:=rE (b+3*W+3+dmL W+dmL W+mmL W+41*W+6-W) (ubModSub_sat hz0 hz1 ht0 (by rw[hqt];exact mL _ (by omega)) hX h4.val);rw[hqt] at ht2
   have ⟨hl,hm⟩:=gcdI hX1 ht0 hm0 hm1;simp[hzr,hnz] at m0 m1 m2 m3 ⊢;rw[m0,m1,m2,m3,hr2,ht2];exact ⟨rfl,rfl,ht1,hl,hm1,hm⟩
def ubGcdAndInv:UB P32 (R 0):=
 let pk:=ubPackList (P:=fun v=>B 2 1 v/\B 3 1 v/\B 4 1 v/\B 5 1 v) [v2,v3,v4,v5]
 let lp:UB (fun v=>P2 v/\4*R 3 v<=R 0 v/\B 4 3 v) (R 0):=uL (2*v3) (egS v3) uGS (a8 (lf v1) (lf v2) (lf v3) (lf v4) (lf v0+v0*lf (egS v3)-4*lf v3) (lf v0+v0*lf (egS v3)-3*lf v3) (lf v0+v0*lf (egS v3)-2*lf v3) (lf v0+v0*lf (egS v3)-lf v3))
 uS (uC (uC (uC (uC (u0 ubDivMod (a4 v2 v3 v4 v5)) ubConst0Bus (a2 v2 v3)) ubPow2Bus (a4 v1 v2 v3 0))
   pk (a5 v3 v5 (v0+eDm v3-v3) (v0+eDm v3) (v0+eDm v3+v3)) (fun _ h=>by simp[dmL] at h ⊢;omega)) lp (a4 v1 v2 v3 v5) (fun _ h=>by simp[pk] at h ⊢;omega)) (eGcd v3) (fun _=>by simp[pk,lp,uL,gcdL];omega)
@[simp] lemma ubGcdAndInv_len(v):ubGcdAndInv.len v=gcdL (R 3 v):=rfl
lemma eucI{r0 r1 t0 t1:Nat->Nat}{W A X:Nat}(hX1:1<X)(hX:X<2^W)(h0:r0 0=X/\r1 0=A % X/\t0 0=0/\t1 0=1)
    (hst:∀ t<2*W,r1 t<X->t0 t<X->t1 t<X->(t0 t*A) % X=r0 t % X->(t1 t*A) % X=r1 t % X->
      r0 (t+1)=(if r1 t=0 then r0 t else r1 t)/\r1 (t+1)=(if r1 t=0 then 0 else r0 t % r1 t)/\t0 (t+1)<X/\t1 (t+1)<X/\(t0 (t+1)*A) % X=r0 (t+1) % X/\(t1 (t+1)*A) % X=r1 (t+1) % X):
    r0 (2*W)=Nat.gcd A X/\t0 (2*W)<X/\(t0 (2*W)*A) % X=Nat.gcd A X % X:=by
 have hi:∀ t ≤ 2*W,Nat.gcd (r0 t) (r1 t)=Nat.gcd A X/\r1 t<X/\t0 t<X/\t1 t<X/\(t0 t*A) % X=r0 t % X/\(t1 t*A) % X=r1 t % X:=fun t ht=>by
  induction t with
  | zero=>rcases h0 with ⟨e0,e1,e2,e3⟩;rw[e0,e1,e2,e3];exact ⟨by rw[Nat.gcd_comm,<-Nat.gcd_rec,Nat.gcd_comm],mL _ (by omega),by omega,hX1,by simp,by simp⟩
  | succ t ih=>
   have ⟨hg,a,b,c,d,e⟩:=ih (by omega);have ⟨n0,n1,b',c',d',e'⟩:=hst t (by omega) a b c d e
   by_cases z:r1 t=0
   · simp only[z,↓reduceIte] at n0 n1;exact ⟨by rw[n0,n1,Nat.gcd_zero_right];simpa[z] using hg,by omega,b',c',d',e'⟩
   · simp only[z,↓reduceIte] at n0 n1;exact ⟨by rw[n0,n1,Nat.gcd_comm,<-Nat.gcd_rec,Nat.gcd_comm,hg],by rw[n1];exact lt_trans (mL _ (by omega)) a,b',c',d',e'⟩
 have hh:∀ k ≤ W,r1 (2*k)<2^(W-k):=fun k hk=>by
  induction k with
  | zero=>simpa using lt_trans (hi 0 (by omega)).2.1 hX
  | succ k ih=>
   have hp:=ih (by omega)
   have s1:=by have ⟨_,a,b,c,d,e⟩:=hi (2*k) (by omega);exact hst _ (by omega) a b c d e
   have s2:=by have ⟨_,a,b,c,d,e⟩:=hi (2*k+1) (by omega);exact hst _ (by omega) a b c d e
   rw[show 2*(k+1)=(2*k+1)+1 by omega,s2.2.1];have:2^(W-k)=2*2^(W-(k+1)):=by rw[show W-k=(W-(k+1))+1 by omega,pow_succ']
   by_cases z1:r1 (2*k)=0
   · rw[s1.2.1];simp[z1]
   · rw[s1.1,s1.2.1];simp only[z1,↓reduceIte];by_cases z2:r0 (2*k) % r1 (2*k)=0
     · simp[z2]
     · simp only[z2,↓reduceIte];set a':=r1 (2*k);set b':=r0 (2*k) % a';have:=mL (r0 (2*k)) (show 0<a' by omega)
       have:2*(a' % b')<a':=by
        by_cases h2:2*b'<=a'
        · have:=mL a' (show 0<b' by omega);omega
        · rw[Nat.mod_eq_sub_mod (by omega),mE (by omega)];omega
       omega
 have hf:r1 (2*W)=0:=by have:=hh W le_rfl;simp at this;exact this
 have ⟨hg,_,ht0,_,hm0,_⟩:=hi (2*W) le_rfl;rw[hf,Nat.gcd_zero_right] at hg;exact ⟨hg,ht0,by rw[hm0,hg]⟩
theorem ubGcdAndInv_sat{b z0 z1 W a X}(hz0:w z0=0)(hz1:w z1=1)(hX1:1<V w W X)(hX:2*V w W X<=2^W)(h:SB w b (ubGcdAndInv.code [b,z0,z1,W,a,X])):
    let e:=b+gcdL W-4*W;V w W e=Nat.gcd (V w W a) (V w W X)/\V w W (e+2*W)<V w W X/\(V w W (e+2*W)*V w W a) % V w W X=Nat.gcd (V w W a) (V w W X) % V w W X:=by
 have hW:=wP hX1;have hh:HB w b _:=⟨h⟩;dsimp only[ubGcdAndInv,uS] at hh
 have ⟨hh,h4⟩:=hs hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3 h4
 have haR:=rE (b+dmL W-W) (ubDivMod_sat hz1 (by omega) hX h0'.val).2 (by dsimp[dmL];omega)
 have h0b:=ubConst0Bus_sat hz1 h1.val;have h1b:=rE (b+dmL W+W) (ubPow2Bus_sat hz0 hz1 h2.val);simp[show 0<W by omega] at h1b
 rw[show b+(dmL W+W+W+8*W)=b+dmL W+10*W by omega] at h4
 have hlp:=hL h4;simp only[nA,nS,nM,nK,vgS,r0,rS] at hlp;set pos:Nat->Nat:=fun t=>b+dmL W+10*W+t*gsL W-4*W
 have hres:=eucI (r0:=fun t=>V w W (pos t)) (r1:=fun t=>V w W (pos t+W)) (t0:=fun t=>V w W (pos t+2*W)) (t1:=fun t=>V w W (pos t+3*W)) (W:=W) (A:=V w W a) (X:=V w W X) hX1 (by omega)
  (by have p0:=pkA 0 (pos 0) h3 (e:=by simp[pos];omega);have p1:=pkA 1 (pos 0+W) h3 (e:=by simp[pos];omega);have p2:=pkA 2 (pos 0+2*W) h3 (e:=by simp[pos];omega);have p3:=pkA 3 (pos 0+3*W) h3 (e:=by simp[pos];omega);simp at p0 p1 p2 p3;exact ⟨p0,p1.trans haR,p2.trans h0b,p3.trans h1b⟩)
  (fun t ht a' b' c' d' e'=>by
   have ht':=hlp t ht;simp only[r0,rS,tC] at ht'
   have hp:b+dmL W+10*W+t*gsL W=pos t+4*W:=(by simp[pos];omega);rw[hp] at ht'
   simp only[show pos t+4*W-4*W=pos t by omega,show pos t+4*W-3*W=pos t+W by omega,show pos t+4*W-2*W=pos t+2*W by omega,show pos t+4*W-W=pos t+3*W by omega] at ht'
   have hs:=uGS_sat hz0 hz1 hX1 hX a' b' c' d' e' ht'
   rwa[show pos t+4*W+gsL W-4*W=pos (t+1) by simp[pos,add_mul];omega] at hs)
 rwa[show pos (2*W)=b+gcdL W-4*W by simp[pos,gcdL];omega] at hres
lemma smE(A m d C:Nat)(hd:d<=1):min (min (2*min (A*m) C) C+d*min A C) C=min (A*(2*m+d)) C:=by
 rcases (show d=0\/d=1 by omega) with rfl|rfl
 · rw[show A*(2*m+0)=2*(A*m) by ring];set k:=A*m;simp only[zero_mul,add_zero,mD];split_ifs<;>omega
 · rw[show A*(2*m+1)=2*(A*m)+A by ring];set k:=A*m;simp only[one_mul,mD];split_ifs<;>omega
def eSm(w:NE):NE:=19*w+2+w*(64*w+8)
def smL(W:Nat):Nat:=19*W+2+W*(64*W+8)
@[simp] lemma vSm(w v):(eSm w).val v=smL (w.val v):=rfl
def ubSatMul:UB P33 (R 0):=
 uS (uC (uC (uC (u0 ubSub (a4 v2 v3 v4 v6)) ubMux (a4 v3 (v0+10*v3+1) v6 v4)) ubConst0Bus (a2 v2 v3))
   (uFL ubSatAdd (fun w=>29*w+4) (fun W=>29*W+4) (fun _ _=>rfl) ubSatAdd_len (fun _=>by omega)) (a6 v1 v2 v3 (v0+17*v3+2) v5 v6)) (eSm v3) (fun _=>by dsimp[uFL,uL,smL];ring)
@[simp] lemma ubSatMul_len(v):ubSatMul.len v=smL (R 3 v):=rfl
lemma ubSatMul_sat{b z0 z1 W a x cap}(hz0:w z0=0)(hz1:w z1=1)(hcap:2*V w W cap<2^W)(h:SB w b (ubSatMul.code [b,z0,z1,W,a,x,cap])):
    V w W (b+smL W-W)=min (V w W a*V w W x) (V w W cap):=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubSatMul,uS] at hh
 have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3
 have hg:=(ubSub_sat hz1 h0'.val).1;have hm:=rE (b+17*W+2) (ubMux_sat h1.val)
 have hac:V w W (b+17*W+2)=min (V w W a) (V w W cap):=by
  rw[hm,hg];by_cases hl:V w W cap<=V w W a
  · simp[hl]
  · simp[hl,mD];omega
 have hz:=rE (b+18*W+2) (ubConst0Bus_sat hz1 h2.val)
 have hr:=uFL_sat (b0:=b+18*W+2) (W:=W) (·<=V w W cap) (fun u t=>min (u+t) (V w W cap)) (fun m=>min (V w W a*m) (V w W cap))
  (fun b' u t hu ht ho=>rE (b'+(29*W+4)-W) (ubSatAdd_sat hz0 hz1 (by omega) ho.val)) (by simp[hz]) (by rw[hac];exact mR _ _)
  (fun _=>mR _ _) (fun _ _ _ _=>mR _ _)
  (fun m d hd=>by have hs:=smE (V w W a) m d (V w W cap) hd;rw[<-hac] at hs;rcases (show d=0\/d=1 by omega) with rfl|rfl<;>simpa[two_mul] using hs)
  (by rwa[show b+(12*W+2+6*W+W)=b+18*W+2+W by omega] at h3)
 exact rE (b+smL W-W) hr (by dsimp[smL];rw[show 2*(29*W+4)+6*W=64*W+8 by omega];omega)
lemma spE(A m d C:Nat)(hC:1<=C)(hd:d<=1):(if d=1 then min (min (min (A^m) C*min (A^m) C) C*A) C else min (min (A^m) C*min (A^m) C) C)=min (A^(2*m+d)) C:=by
 have hsq:min (min (A^m) C*min (A^m) C) C=min (A^(2*m)) C:=by
  rw[show 2*m=m+m by omega,pow_add];set x:=A^m;by_cases h:x<=C
  · simp[Nat.min_eq_left h]
  · rw[Nat.min_eq_right (by omega:C<=x),Nat.min_eq_right (by nlinarith),Nat.min_eq_right (by nlinarith)]
 rcases (show d=0\/d=1 by omega) with rfl|rfl
 · simpa using hsq
 · simp only[↓reduceIte,hsq,pow_succ];by_cases h:A^(2*m)<=C
   · rw[Nat.min_eq_left h]
   · have:1<=A:=by by_contra h0;have:A=0:=(by omega);subst this;cases m with | zero=>simp at h;omega | succ k=>rw[show 2*(k+1)=2*k+2 by omega,Nat.zero_pow (by omega)] at h;omega
     rw[Nat.min_eq_right (by omega:C<=A^(2*m)),Nat.min_eq_right (by nlinarith),Nat.min_eq_right (by nlinarith)]
def eSp(w:NE):NE:=w+w*(2*eSm w+6*w)
def spL(W:Nat):Nat:=W+W*(2*smL W+6*W)
@[simp] lemma vSp(w v):(eSp w).val v=spL (w.val v):=rfl
def ubSatPow:UB P33 (R 0):=uS (uC (u0 ubPow2Bus (a4 v1 v2 v3 0)) (uFL ubSatMul eSm smL vSm ubSatMul_len (fun _=>by dsimp[smL];omega)) (a6 v1 v2 v3 v4 v5 v6)) (eSp v3) (fun _=>by simp[uFL,uL,spL])
@[simp] lemma ubSatPow_len(v):ubSatPow.len v=spL (R 3 v):=rfl
theorem ubSatPow_sat{b z0 z1 W a e cap}(hz0:w z0=0)(hz1:w z1=1)(hC1:1<=V w W cap)(hcap:2*V w W cap<2^W)(h:SB w b (ubSatPow.code [b,z0,z1,W,a,e,cap])):
    V w W (b+spL W-W)=min (V w W a^V w W e) (V w W cap):=by
 have hW:1<=W:=by by_contra h0;have:W=0:=(by omega);subst this;simp[readNat] at hC1
 have hh:HB w b _:=⟨h⟩;dsimp only[ubSatPow,uS] at hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1
 have h1b:=ubPow2Bus_sat hz0 hz1 h0'.val;simp[show 0<W by omega] at h1b
 exact rE (b+spL W-W) (uFL_sat (b0:=b) (fun _=>True) (fun u t=>min (u*t) (V w W cap)) (fun m=>min (V w W a^m) (V w W cap))
  (fun b' u t _ _ ho=>ubSatMul_sat hz0 hz1 hcap ho.val) (by simp[h1b,hC1]) trivial (fun _=>trivial) (fun _ _ _ _=>trivial)
  (fun m d hd=>spE (V w W a) m d (V w W cap) hC1 hd) h1) (by dsimp[spL];omega)
def erS(w:NE):NE:=30*w+4+eSp w
def rsL(W:Nat):Nat:=30*W+4+spL W
@[simp] lemma vrS(w v):(erS w).val v=rsL (w.val v):=rfl
def erF(w n:NE):NE:=w+n*erS w
def rtL(W n:Nat):Nat:=W+n*rsL W
@[simp] lemma vrF(w n v):(erF w n).val v=rtL (w.val v) (n.val v):=rfl
def uRS:UB P34 (R 0):=
 uS (uC (uC (uC (uC (u0 ubPow2Bus (a4 v1 v2 v3 v8)) ubAdd (a4 v1 v3 v7 v0)) ubSatPow (a6 v1 v2 v3 (v0+11*v3+2) v4 v6))
   ubLe (a4 v2 v3 (v0+12*v3+2+eSp v3-v3) v5) (fun _ h=>by simp[spL] at h ⊢;omega)) ubMux (a4 v3 (v0+22*v3+3+eSp v3) (v0+11*v3+2) v7)) (erS v3) (fun _=>by simp[rsL];omega)
@[simp] lemma uRS_len(v):uRS.len v=rsL (R 3 v):=rfl
lemma uRS_sat{b z0 z1 W e X cap r sh}(hz0:w z0=0)(hz1:w z1=1)(hsh:sh<W)(hadd:V w W r+2^sh<2^W)(hC1:1<=V w W cap)(hcap:2*V w W cap<2^W)(hcapX:V w W X<V w W cap)
    (h:HB w b (uRS.code [b,z0,z1,W,e,X,cap,r,sh])):V w W (b+rsL W-W)=if (V w W r+2^sh)^V w W e<=V w W X then V w W r+2^sh else V w W r:=by
 dsimp only[uRS,uS] at h;have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3 h4
 have hb:=ubPow2Bus_sat hz0 hz1 h0'.val;simp[hsh] at hb
 have hc':=rE (b+11*W+2) (ubAdd_sat hz0 h1.val).1;rw[hb,mE hadd] at hc'
 have hpw:=rE (b+12*W+2+spL W-W) (ubSatPow_sat hz0 hz1 hC1 hcap h2.val) (by dsimp[spL];omega);rw[hc'] at hpw
 have hok:=wE (b+22*W+3+spL W) (ubLe_sat hz1 h3.val);rw[hpw] at hok
 rw[rE (b+rsL W-W) (ubMux_sat h4.val) (by dsimp[rsL];omega),hok,hc']
 have hi:min ((V w W r+2^sh)^V w W e) (V w W cap)<=V w W X↔(V w W r+2^sh)^V w W e<=V w W X:=by simp only[mD];split_ifs<;>omega
 by_cases hl:(V w W r+2^sh)^V w W e<=V w W X<;>simp[hl,hi]
def uRF:UB (fun v=>P2 v/\B 5 3 v/\B 6 3 v/\B 7 3 v) (R 0):=
 let lp:UB (fun v=>P2 v/\R 3 v<=R 0 v/\B 5 3 v/\B 6 3 v/\B 7 3 v) (R 0):=uL v4 (erS v3) uRS (a8 (lf v1) (lf v2) (lf v3) (lf v5) (lf v6) (lf v7) (lf v0+v0*lf (erS v3)-lf v3) (lf v4-1-v0))
 uS (uC (u0 ubConst0Bus (a2 v2 v3)) lp (a7 v1 v2 v3 v4 v5 v6 v7)) (erF v3 v4) (fun _=>by simp[lp,uL,rtL])
@[simp] lemma uRF_len(v):uRF.len v=rtL (R 3 v) (R 4 v):=rfl
lemma uRF_sat{b z0 z1 W n e X cap}(hz0:w z0=0)(hz1:w z1=1)(hnW:n<=W)(hE:1<=V w W e)(hXlt:V w W X<2^n)(hC1:1<=V w W cap)(hcap:2*V w W cap<2^W)(hcapX:V w W X<V w W cap)
    (h:HB w b (uRF.code [b,z0,z1,W,n,e,X,cap])):let r:=V w W (b+rtL W n-W);r^V w W e<=V w W X/\V w W X<(r+1)^V w W e:=by
 dsimp only[uRF,uS] at h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1
 have hz:=ubConst0Bus_sat hz1 h0'.val;have hlp:=hL h1;simp only[nA,nS,nM,nK,vrS,r0,rS] at hlp
 have hi:∀ j ≤ n,let r:=V w W (b+j*rsL W);r+2^(n-j)<=2^n/\r^V w W e<=V w W X/\V w W X<(r+2^(n-j))^V w W e:=fun j hj=>by
  induction j with
  | zero=>simp only[zero_mul,add_zero,Nat.sub_zero,hz,zero_add];exact ⟨le_rfl,by rw[Nat.zero_pow (by omega)];omega,lt_of_lt_of_le hXlt (by simpa using Nat.pow_le_pow_right (Nat.two_pow_pos n) hE)⟩
  | succ j ih=>
   have ⟨hbd,hl,hg⟩:=ih (by omega);have ht':=hlp j (by omega);simp only[r0,rS,tC] at ht';rw[show b+W+j*rsL W-W=b+j*rsL W by omega] at ht'
   have hp2:2^(n-j)=2^(n-1-j)+2^(n-1-j):=by rw[show n-j=(n-1-j)+1 by omega,pow_succ'];omega
   have:2^n<=2^W:=Nat.pow_le_pow_right (by decide) hnW;have:=Nat.two_pow_pos (n-1-j)
   have hs:=rE (b+(j+1)*rsL W) (uRS_sat hz0 hz1 (by omega) (by omega) hC1 hcap hcapX ht') (by rw[add_mul,one_mul];omega)
   rw[hs,show n-(j+1)=n-1-j by omega];split_ifs with hc'
   · exact ⟨by omega,hc',by rw[add_assoc,<-hp2];exact hg⟩
   · exact ⟨by omega,hl,Nat.lt_of_not_ge hc'⟩
 have hf:=hi n le_rfl;dsimp only at hf ⊢;rw[show b+n*rsL W=b+rtL W n-W by dsimp[rtL];omega,Nat.sub_self,pow_zero] at hf;exact ⟨hf.2.1,hf.2.2⟩
def epS(w n:NE):NE:=erF w n+eSp w+70*w+19
def psL(W n:Nat):Nat:=rtL W n+spL W+70*W+19
@[simp] lemma vpS(w n v):(epS w n).val v=psL (w.val v) (n.val v):=rfl
def ePp(w n:NE):NE:=18*w+2+n*epS w n
def ppL(W n:Nat):Nat:=18*W+2+n*psL W n
@[simp] lemma vPp(w n v):(ePp w n).val v=ppL (w.val v) (n.val v):=rfl
def uPS:UB (fun v=>P2 v/\B 5 3 v/\B 6 3 v/\B 7 3 v/\B 8 3 v/\B 9 3 v) (R 0):=
 let p1:=v0+erF v3 v4;let p2:=p1+eSp v3
 uS (uC (uC (uC (uC (uC (uC (uC (uC (u0 uRF (a7 v1 v2 v3 v4 v8 v5 v6)) ubSatPow (a6 v1 v2 v3 (p1-v3) v8 v6) (fun _ h=>by simp[p1,rtL] at h ⊢;omega))
   ubEq (a4 v2 v3 (p2-v3) v5) (fun _ h=>by simp[p2,p1,spL] at h ⊢;omega))
   ubLt (a4 v2 v3 (p1-v3) v5) (fun _ h=>by simp[p1,rtL] at h ⊢;omega))
   ubLe (a4 v2 v3 v7 (p1-v3)) (fun _ h=>by simp[p1,rtL] at h ⊢;omega))
   uA4 (a4 (p2+24*v3+5) (p2+36*v3+8) (p2+46*v3+10) (p2+46*v3+10)) (fun _ _=>by simp[p2,p1];omega))
   ubMux (a4 v3 (p2+48*v3+16) (p1-v3) v9) (fun _ h=>by simp[p2,p1,rtL] at h ⊢;omega))
   ubAdd1Bit (a4 v2 v3 v8 v2)) pk2 (a3 v3 (p2+65*v3+19) (p2+53*v3+17)) (fun _ _=>by simp[p2,p1];omega)) (epS v3 v4) (fun _=>by simp[psL];omega)
@[simp] lemma uPS_len(v):uPS.len v=psL (R 3 v) (R 4 v):=rfl
lemma uPS_sat{b z0 z1 W n X cap two e found}(hz0:w z0=0)(hz1:w z1=1)(hnW:n<=W)(hE:1<=V w W e)(hXlt:V w W X<2^n)(hC1:1<=V w W cap)(hcap:2*V w W cap<2^W)(hcapX:V w W X<V w W cap)(htwo:V w W two=2)
    (h:HB w b (uPS.code [b,z0,z1,W,n,X,cap,two,e,found])):
    let endB:=b+psL W n
    V w W (endB-2*W)=(V w W e+1) % 2^W/\((V w W (endB-W)=V w W found)\/(2<=V w W (endB-W)/\V w W (endB-W)<V w W X/\V w W (endB-W)^V w W e=V w W X))/\((∃ r,2<=r/\r<V w W X/\r^V w W e=V w W X)->2<=V w W (endB-W)/\V w W (endB-W)<V w W X/\V w W (endB-W)^V w W e=V w W X):=by
 dsimp only[uPS,uS] at h;have ⟨h,h8⟩:=hs h;have ⟨h,h7⟩:=hs h;have ⟨h,h6⟩:=hs h;have ⟨h,h5⟩:=hs h;have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3 h4 h5 h6 h7 h8
 have ⟨hrl,hrg⟩:=uRF_sat hz0 hz1 hnW hE hXlt hC1 hcap hcapX h0';have hpw:=ubSatPow_sat hz0 hz1 hC1 hcap h1.val;set rV:=V w W (b+rtL W n-W)
 have hpeq:V w W (b+rtL W n+spL W-W)=V w W X↔rV^V w W e=V w W X:=by rw[hpw];simp only[mD];split_ifs<;>omega
 have c1:=wE (b+rtL W n+spL W+24*W+5) (ubEq_sat hz1 h2.val);simp only[hpeq] at c1
 have c2:=wE (b+rtL W n+spL W+36*W+8) (ubLt_sat hz1 h3.val);have c3:=wE (b+rtL W n+spL W+46*W+10) (ubLe_sat hz1 h4.val);rw[htwo] at c3
 have hhit:=wE (b+rtL W n+spL W+48*W+16) (uA4_sat h5.val);simp only[c1,c2,c3,f1] at hhit
 have hmx:=rE (b+rtL W n+spL W+53*W+17) (ubMux_sat h6.val);rw[hhit] at hmx
 have he':=rE (b+rtL W n+spL W+65*W+19) (ubAdd1Bit_sat hz1 h7.val);rw[hz1,Fin.val_one] at he'
 have p0:=pkA 0 (b+psL W n-2*W) h8 (e:=by simp[psL];omega);have p1:=pkA 1 (b+psL W n-W) h8 (e:=by simp[psL];omega);simp at p0 p1
 refine ⟨p0.trans he',?_,?_⟩
 · rw[p1,hmx];by_cases hc':rV^V w W e=V w W X/\rV<V w W X/\2<=rV<;>simp[rV,hc']
 · rintro ⟨r,hr2,hrX,hrE⟩
   have hreq:rV=r:=by
    by_contra hne;rcases lt_or_gt_of_ne hne with h1'|h2'
    · have:=Nat.pow_le_pow_left (show rV+1<=r by omega) (V w W e);omega
    · have:=Nat.pow_lt_pow_left h2' (by omega:V w W e≠0);omega
   rw[p1,hmx];simp[rV,hreq,hr2,hrX,hrE]
def ubPerfectPower:UB (fun v=>P2 v/\B 5 3 v) (R 0):=
 let lp:UB (fun v=>P2 v/\2*R 3 v<=R 0 v/\B 5 3 v/\B 6 3 v/\B 7 3 v) (R 0):=uL v4 (epS v3 v4) uPS (a9 (lf v1) (lf v2) (lf v3) (lf v4) (lf v5) (lf v6) (lf v7) (lf v0+v0*lf (epS v3 v4)-2*lf v3) (lf v0+v0*lf (epS v3 v4)-lf v3))
 uS (uC (uC (uC (uC (uC (u0 ubPow2Bus (a4 v1 v2 v3 0)) ubAdd (a4 v1 v3 v5 v0)) ubPow2Bus (a4 v1 v2 v3 1)) ubConst0Bus (a2 v2 v3))
   pk2 (a3 v3 (v0+12*v3+2) (v0+13*v3+2))) lp (a7 v1 v2 v3 v4 v5 (v0+11*v3+2) (v0+12*v3+2))) (ePp v3 v4) (fun _=>by simp[lp,uL,ppL];omega)
@[simp] lemma ubPerfectPower_len(v):ubPerfectPower.len v=ppL (R 3 v) (R 4 v):=rfl
theorem ubPerfectPower_sat{b z0 z1 W n X}(hz0:w z0=0)(hz1:w z1=1)(hnW:n+2<=W)(hXlt:V w W X<2^n)(h:SB w b (ubPerfectPower.code [b,z0,z1,W,n,X])):
    let f:=V w W (b+ppL W n-W);(0<f->2<=f/\f<V w W X/\∃ e,2<=e/\f^e=V w W X)/\((∃ r e,2<=r/\2<=e/\r^e=V w W X)->0<f):=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubPerfectPower,uS] at hh
 have ⟨hh,h5⟩:=hs hh;have ⟨hh,h4⟩:=hs hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3 h4 h5
 have h1b:=ubPow2Bus_sat hz0 hz1 h0'.val;simp[show 0<W by omega] at h1b
 have h2nW:2*(V w W X+1)<2^W:=by have:2^(n+2)<=2^W:=Nat.pow_le_pow_right (by decide) hnW;have:2^(n+2)=4*2^n:=(by rw[pow_add];ring);omega
 have hcap:=rE (b+11*W+2) (ubAdd_sat hz0 h1.val).1;rw[h1b,mE (by omega)] at hcap
 have h2b:=rE (b+12*W+2) (ubPow2Bus_sat hz0 hz1 h2.val);simp[show 1<W by omega] at h2b;have h0b:=rE (b+13*W+2) (ubConst0Bus_sat hz1 h3.val)
 rw[show b+(W+(11*W+2)+W+W+4*W)=b+18*W+2 by omega] at h5
 have hlp:=hL h5;simp only[nA,nS,nM,nK,vpS,r0,rS] at hlp
 have h2p:n+2<2^W:=by have h1':∀ k,k+2<=2^(k+1):=fun k=>(by induction k with | zero=>decide | succ k ih=>rw[pow_succ'];omega);have:=h1' n;have:2^(n+1)<2^W:=Nat.pow_lt_pow_right (by decide) (by omega);omega
 set pos:Nat->Nat:=fun t=>b+18*W+2+t*psL W n
 have hi:∀ t ≤ n,V w W (pos t-2*W)=t+2/\(0<V w W (pos t-W)->2<=V w W (pos t-W)/\V w W (pos t-W)<V w W X/\∃ e,2<=e/\V w W (pos t-W)^e=V w W X)/\(∀ e,2<=e->e<t+2->(∃ r,2<=r/\r<V w W X/\r^e=V w W X)->0<V w W (pos t-W)):=fun t ht=>by
  induction t with
  | zero=>have p0:=pkA 0 (pos 0-2*W) h4 (e:=by simp[pos];omega);have p1:=pkA 1 (pos 0-W) h4 (e:=by simp[pos];omega);simp at p0 p1;rw[p0,p1,h2b,h0b];exact ⟨rfl,by omega,fun _ _ _=>by omega⟩
  | succ t ih=>
   have ⟨he,hsnd,hcmp⟩:=ih (by omega);have ht':=hlp t (by omega);simp only[r0,rS,tC] at ht';rw[show b+18*W+2+t*psL W n=pos t by rfl] at ht'
   have hs:=uPS_sat hz0 hz1 (by omega) (by rw[he];omega) hXlt (by rw[hcap];omega) (by rw[hcap];omega) (by rw[hcap];omega) h2b ht'
   rw[show pos t+psL W n=pos (t+1) by simp[pos,add_mul];omega,he] at hs
   refine ⟨by rw[hs.1,mE (by omega)],fun hp=>?_,fun e h2' hl hex=>?_⟩
   · rcases hs.2.1 with h1'|h2'
     · rw[h1'];exact hsnd (by omega)
     · exact ⟨h2'.1,h2'.2.1,t+2,by omega,h2'.2.2⟩
   · by_cases eq:e=t+2
     · subst eq;have:=hs.2.2 hex;omega
     · have:=hcmp e h2' (by omega) hex;rcases hs.2.1 with _|_<;>omega
 have ⟨_,hsnd,hcmp⟩:=hi n le_rfl;rw[show pos n=b+ppL W n by simp[pos,ppL];omega] at hsnd hcmp
 refine ⟨hsnd,fun ⟨r,e,hr2,he2,hrE⟩=>hcmp e he2 ?_ ⟨r,hr2,by rw[<-hrE];exact lt_of_eq_of_lt (pow_one r).symm (Nat.pow_lt_pow_right (by omega) (by omega)),hrE⟩⟩
 have:e<n:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (lt_of_le_of_lt (Nat.pow_le_pow_left hr2 e) (by rwa[hrE]));omega
def ePop(w k:NE):NE:=w+k*(12*w+3)
def popL(W K:Nat):Nat:=W+K*(12*W+3)
@[simp] lemma vPop(w k v):(ePop w k).val v=popL (w.val v) (k.val v):=rfl
def uOS:UB (fun v=>T 1 v/\B 3 2 v/\T 4 v) (R 0):=uS (uC (u0 ubNot (a1 v4)) ubAdd1Bit (a4 v1 v2 v3 v0)) (12*v2+3)
@[simp] lemma uOS_len(v):uOS.len v=12*R 2 v+3:=rfl
def ubPopcountZeros:UB (fun v=>T 1 v/\R 4 v+R 3 v<=R 0 v) (R 0):=
 let st:NE:=12*v2+3;let lp:UB (fun v=>T 1 v/\R 2 v<=R 0 v/\R 4 v+R 3 v<=R 0 v) (R 0):=uL v3 st uOS (a4 (lf v1) (lf v2) (lf v0+v0*lf st-lf v2) (lf v4+v0)) (fun _ h=>by simp[st] at h ⊢;omega)
 uS (uC (u0 ubConst0Bus (a2 v1 v2)) lp (a4 v1 v2 v3 v4)) (ePop v2 v3) (fun _=>by simp[lp,uL,st,popL])
@[simp] lemma ubPopcountZeros_len(v):ubPopcountZeros.len v=popL (R 2 v) (R 3 v):=rfl
lemma ubPopcountZeros_sat{b z1 W K bits}(hz1:w z1=1)(hK:K<2^W)(h:SB w b (ubPopcountZeros.code [b,z1,W,K,bits])):
    V w W (b+popL W K-W)=∑ i:Fin K,if w (bits+i.val)=0 then 1 else 0:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubPopcountZeros,uS] at hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1
 have hz:=ubConst0Bus_sat hz1 h0'.val;have hlp:=hL h1;simp only[nA,nS,nM,nK,r0,rS] at hlp
 have hi:∀ t ≤ K,V w W (b+t*(12*W+3))=∑ i:Fin t,if w (bits+i.val)=0 then 1 else 0:=fun t ht=>by
  induction t with
  | zero=>simp[hz]
  | succ t ih=>
   have ht':=hlp t (by omega);simp only[r0,rS,tC] at ht';dsimp only[uOS,uS] at ht'
   have ⟨hn,ha⟩:=h0c ht';simp at hn ha
   have hadd:=rE (b+(t+1)*(12*W+3)) (ubAdd1Bit_sat hz1 ha.val) (by ring)
   rw[show b+W+t*(12*W+3)-W=b+t*(12*W+3) by omega,ih (by omega),ubNot_sat hn.val] at hadd
   have:=sLe (fun i:Fin t=>w (bits+i.val)=0);have hb:(1-w (bits+t)).val=if w (bits+t)=0 then 1 else 0:=by generalize w (bits+t)=c;fin_cases c<;>decide
   rw[Fin.sum_univ_castSucc,Fin.val_last,hadd,hb,mE (by split_ifs<;>omega)];rfl
 exact rE (b+popL W K-W) (hi K le_rfl) (by dsimp[popL];omega)
def quadrantBits(C S K:Nat):Bool×Bool:=
 let cPos:=decide (K<=2*C);let sPos:=decide (K<=2*S);let absC:=if cPos then 2*C-K else K-2*C;let absS:=if sPos then 2*S-K else K-2*S;let cDom:=decide (absS<=absC);((cDom && !cPos) || (!cDom && !sPos),!cDom)
def quadrantVal(hi lo:Bool):Nat:=(if hi then 2 else 0)+(if lo then 1 else 0)
def uAD:UB Q12 (R 0):=uS (uC (uC ubSub ubSub (a4 v1 v2 v4 v3)) ubMux (a4 v2 (v0+10*v2+1) (v0+11*v2+2) (v0+23*v2+4))) (30*v2+4)
@[simp] lemma uAD_len(v):uAD.len v=30*R 2 v+4:=rfl
lemma uAD_sat{b z1 W a y}(hz1:w z1=1)(h:HB w b (uAD.code [b,z1,W,a,y])):
    w (b+10*W+1)=(if V w W y<=V w W a then 1 else 0)/\V w W (b+29*W+4)=if decide (V w W y<=V w W a) then V w W a-V w W y else V w W y-V w W a:=by
 dsimp only[uAD,uS] at h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=hs h;simp at h1 h2
 have ⟨hg,d1⟩:=ubSub_sat hz1 h0'.val;have d2:=(ubSub_sat hz1 h1.val).2
 have hm:=rE (b+29*W+4) (ubMux_sat h2.val);refine ⟨hg,?_⟩;rw[hm,hg];by_cases hl:V w W y<=V w W a
 · simp[hl,d1 hl]
 · simp[hl,rE (b+23*W+4) (d2 (by omega))]
def uQL:UB P3 (R 0):=ubGates [(v1,v1),(v2,v2),(v3,v3),(v3,v0),(v0+2,v0+1),(v0+3,v0+4),(v3,v3)]
@[simp] lemma uQL_len(v):uQL.len v=7:=rfl
lemma uQL_sat{b cP sP cD}(h:SB w b (uQL.code [b,cP,sP,cD])):
    ∀ (bc bs bd:Bool),w cP=(if bc then 1 else 0)->w sP=(if bs then 1 else 0)->w cD=(if bd then 1 else 0)->w (b+5)=(if (bd&&!bc)||(!bd&&!bs) then 1 else 0)/\w (b+6)=(if !bd then 1 else 0):=by
 rcases h with ⟨g0,g1,g2,g3,g4,g5,g6,-⟩;simp[SatB] at g0 g1 g2 g3 g4 g5 g6;intro bc bs bd hc' hs hd;rw[g5,g6,g3,g4,g0,g1,g2,hc',hs,hd];cases bc<;>cases bs<;>cases bd<;>decide
def eQuad(w:NE):NE:=76*w+17
def quadL(W:Nat):Nat:=76*W+17
@[simp] lemma vQuad(w v):(eQuad w).val v=quadL (w.val v):=rfl
def ubQuadrant:UB P33 (R 0):=
 uS (uC (uC (uC (uC (uC (u0 ubShl1 (a3 v3 v4 v1)) ubShl1 (a3 v3 v5 v1)) uAD (a4 v2 v3 (v0+v3) v6)) uAD (a4 v2 v3 (v0+3*v3) v6)) ubLe (a4 v2 v3 (v0+63*v3+8) (v0+33*v3+4))) uQL (a3 (v0+14*v3+1) (v0+44*v3+5) (v0+74*v3+9))) (eQuad v3) (fun _=>by simp[quadL];omega)
@[simp] lemma ubQuadrant_len(v):ubQuadrant.len v=quadL (R 3 v):=rfl
lemma ubQuadrant_sat{b z0 z1 W C S K}(hz0:w z0=0)(hz1:w z1=1)(hW:1<=W)(hC:2*V w W C<2^W)(hS:2*V w W S<2^W)(h:SB w b (ubQuadrant.code [b,z0,z1,W,C,S,K])):
    let q:=quadrantBits (V w W C) (V w W S) (V w W K);w (b+quadL W-2)=(if q.1 then 1 else 0)/\w (b+quadL W-1)=(if q.2 then 1 else 0):=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubQuadrant,uS] at hh
 have ⟨hh,h5⟩:=hs hh;have ⟨hh,h4⟩:=hs hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3 h4 h5
 have hc2:=ubShl1_sat hW h0'.val;rw[hz0,Fin.val_zero,add_zero,mE hC] at hc2
 have hs2:=rE (b+3*W) (ubShl1_sat hW h1.val);rw[hz0,Fin.val_zero,add_zero,mE hS] at hs2
 have ⟨hcP,haC⟩:=uAD_sat hz1 h2;have hcP:=wE (b+14*W+1) hcP;have haC:=rE (b+33*W+4) haC;rw[hc2] at hcP haC
 have ⟨hsP,haS⟩:=uAD_sat hz1 h3;have hsP:=wE (b+44*W+5) hsP;have haS:=rE (b+63*W+8) haS;rw[hs2] at hsP haS
 have hcD:=wE (b+74*W+9) (ubLe_sat hz1 h4.val);rw[haC,haS] at hcD
 set cP:=decide (V w W K<=2*V w W C);set sP:=decide (V w W K<=2*V w W S)
 have hq:=uQL_sat h5.val cP sP (decide ((if sP then 2*V w W S-V w W K else V w W K-2*V w W S)<=(if cP then 2*V w W C-V w W K else V w W K-2*V w W C)))
   (by rw[hcP];dsimp[cP];by_cases h':V w W K<=2*V w W C<;>simp[h']) (by rw[hsP];dsimp[sP];by_cases h':V w W K<=2*V w W S<;>simp[h']) (by rw[hcD];split_ifs<;>simp_all<;>omega)
 exact ⟨wE (b+quadL W-2) hq.1 (by dsimp[quadL];omega),wE (b+quadL W-1) hq.2 (by dsimp[quadL];omega)⟩
def kitaevDecodeBit(hi lo bPrev:Bool):Bool:=xor hi (!lo && bPrev)
def kitaevDecodeAux:List (Bool×Bool)->Bool×Nat×Nat
 | []=>(false,0,0)
 | [(hi,lo)]=>(hi,quadrantVal hi lo,2)
 | (hi,lo)::rest=>let r:=kitaevDecodeAux rest;let b:=kitaevDecodeBit hi lo r.1;(b,(if b then 2^r.2.2 else 0)+r.2.1,r.2.2+1)
def kitaevDecode(L:Nat)(C S:Fin L->Nat)(K:Nat):Nat:=(kitaevDecodeAux (List.ofFn fun j:Fin L=>quadrantBits (C j) (S j) K)).2.1
def ekR(w k:NE):NE:=2*ePop w k+eQuad w
def krL(W K:Nat):Nat:=2*popL W K+quadL W
@[simp] lemma vkR(w k v):(ekR w k).val v=krL (w.val v) (k.val v):=rfl
def ekS(w k:NE):NE:=ekR w k+18*w+11
def ksL(W K:Nat):Nat:=krL W K+18*W+11
@[simp] lemma vkS(w k v):(ekS w k).val v=ksL (w.val v) (k.val v):=rfl
def eKit(w l k:NE):NE:=ekR w k+5*w+2+(l-1)*ekS w k
def kitL(W L K:Nat):Nat:=krL W K+5*W+2+(L-1)*ksL W K
@[simp] lemma vKit(w l k v):(eKit w l k).val v=kitL (w.val v) (l.val v) (k.val v):=rfl
def uKR:UB (fun v=>P2 v/\B 5 3 v/\R 6 v+R 4 v<=R 0 v/\R 7 v+R 4 v<=R 0 v) (R 0):=
 uS (uC (uC (u0 ubPopcountZeros (a4 v2 v3 v4 v6)) ubPopcountZeros (a4 v2 v3 v4 v7)) ubQuadrant (a6 v1 v2 v3 (v0+ePop v3 v4-v3) (v0+2*ePop v3 v4-v3) v5) (fun _ h=>by simp[popL] at h ⊢;omega)) (ekR v3 v4) (fun _=>by simp[krL];omega)
@[simp] lemma uKR_len(v):uKR.len v=krL (R 3 v) (R 4 v):=rfl
lemma uKR_sat{b z0 z1 W K kBus cBits sBits}(hz0:w z0=0)(hz1:w z1=1)(hW:1<=W)(hK:2*K<2^W)(hkB:V w W kBus=K)(h:HB w b (uKR.code [b,z0,z1,W,K,kBus,cBits,sBits])):
    let q:=quadrantBits (∑ i:Fin K,if w (cBits+i.val)=0 then 1 else 0) (∑ i:Fin K,if w (sBits+i.val)=0 then 1 else 0) K
    w (b+krL W K-2)=(if q.1 then 1 else 0)/\w (b+krL W K-1)=(if q.2 then 1 else 0):=by
 dsimp only[uKR,uS] at h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2
 have hC:=ubPopcountZeros_sat hz1 (by omega) h0'.val;have hS:=rE (b+2*popL W K-W) (ubPopcountZeros_sat hz1 (by omega) h1.val) (by dsimp[popL];omega)
 have:=sLe (fun i:Fin K=>w (cBits+i.val)=0);have:=sLe (fun i:Fin K=>w (sBits+i.val)=0)
 have hq:=ubQuadrant_sat hz0 hz1 hW (by omega) (by omega) h2.val;rw[hC,hS,hkB] at hq
 exact ⟨wE (b+krL W K-2) hq.1 (by dsimp[krL];omega),wE (b+krL W K-1) hq.2 (by dsimp[krL];omega)⟩
def uKB:UB P3 (R 0):=ubGates [(v2,v2),(v0,v3),(v0+1,v0+1),(v1,v0+2),(v1,v0+3),(v0+2,v0+3),(v0+4,v0+5)]
@[simp] lemma uKB_len(v):uKB.len v=7:=rfl
lemma uKB_sat{b hi lo bp}(h:SB w b (uKB.code [b,hi,lo,bp])):∀ (bhi blo bpr:Bool),w hi=(if bhi then 1 else 0)->w lo=(if blo then 1 else 0)->w bp=(if bpr then 1 else 0)->w (b+6)=if kitaevDecodeBit bhi blo bpr then 1 else 0:=by
 rcases h with ⟨g0,g1,g2,g3,g4,g5,g6,-⟩;simp[SatB] at g0 g1 g2 g3 g4 g5 g6;intro a c d h1 h2 h3;rw[g6,g4,g5,g3,g2,g1,g0,h1,h2,h3];cases a<;>cases c<;>cases d<;>decide
def uKS:UB (fun v=>P2 v/\B 5 3 v/\R 6 v+R 4 v<=R 0 v/\R 7 v+R 4 v<=R 0 v/\B 9 3 v/\T 10 v) (R 0):=
 let p1:=v0+ekR v3 v4
 uS (uC (uC (uC (uC (uC (u0 uKR (a7 v1 v2 v3 v4 v5 v6 v7)) uKB (a3 (p1-2) (p1-1) v10) (fun _ h=>by simp[p1,krL,quadL] at h ⊢;omega))
   ubPow2Bus (a4 v1 v2 v3 v8)) ubAdd (a4 v1 v3 v9 (p1+7)) (fun _ h=>by simp[p1] at h ⊢;omega))
   ubMux (a4 v3 (p1+6) (p1+11*v3+9) v9) (fun _ h=>by simp[p1] at h ⊢;omega)) ubWireCopy (a1 (p1+6)) (fun _ _=>by simp[p1];omega)) (ekS v3 v4) (fun _=>by simp[ksL];omega)
@[simp] lemma uKS_len(v):uKS.len v=ksL (R 3 v) (R 4 v):=rfl
lemma uKS_sat{b z0 z1 W K kBus cBits sBits sh yPrev bPrev}(hz0:w z0=0)(hz1:w z1=1)(hsh:sh<W)(hK:2*K<2^W)(hkB:V w W kBus=K)(hadd:V w W yPrev+2^sh<2^W)
    (bpr:Bool)(hbp:w bPrev=if bpr then 1 else 0)(h:HB w b (uKS.code [b,z0,z1,W,K,kBus,cBits,sBits,sh,yPrev,bPrev])):
    let q:=quadrantBits (∑ i:Fin K,if w (cBits+i.val)=0 then 1 else 0) (∑ i:Fin K,if w (sBits+i.val)=0 then 1 else 0) K;let nb:=kitaevDecodeBit q.1 q.2 bpr
    V w W (b+ksL W K-W-2)=(if nb then 2^sh else 0)+V w W yPrev/\w (b+ksL W K-1)=(if nb then 1 else 0):=by
 dsimp only[uKS,uS] at h;have ⟨h,h5⟩:=hs h;have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3 h4 h5
 have ⟨hhi,hlo⟩:=uKR_sat hz0 hz1 (by omega) hK hkB h0';have hbit:=uKB_sat h1.val _ _ bpr hhi hlo hbp
 have hpw:=rE (b+krL W K+7) (ubPow2Bus_sat hz0 hz1 h2.val);simp[hsh] at hpw
 have ha:=rE (b+krL W K+11*W+9) (ubAdd_sat hz0 h3.val).1;rw[hpw,mE hadd] at ha
 have hm:=rE (b+ksL W K-W-2) (ubMux_sat h4.val) (by dsimp[ksL];omega);rw[hbit,ha] at hm
 have hwc:=wE (b+ksL W K-1) (ubWireCopy_sat h5.val) (by dsimp[ksL];omega);rw[hbit] at hwc
 refine ⟨?_,hwc⟩;rw[hm];generalize kitaevDecodeBit _ _ bpr=nb;cases nb<;>simp[add_comm]
def ubKitaevDecode:UB (fun v=>P2 v/\1<=R 4 v/\B 6 3 v/\R 7 v+R 4 v*R 5 v<=R 0 v/\R 8 v+R 4 v*R 5 v<=R 0 v) (R 0):=
 let p1:=v0+ekR v3 v5
 let lp:UB (fun v=>P2 v/\R 3 v+2<=R 0 v/\B 6 3 v/\R 7 v+R 4 v*R 5 v<=R 0 v/\R 8 v+R 4 v*R 5 v<=R 0 v) (R 0):=
   uL (v4-1) (ekS v3 v5) uKS (a10 (lf v1) (lf v2) (lf v3) (lf v5) (lf v6) (lf v7+(lf v4-2-v0)*lf v5) (lf v8+(lf v4-2-v0)*lf v5) (v0+2) (lf v0+v0*lf (ekS v3 v5)-(lf v3+2)) (lf v0+v0*lf (ekS v3 v5)-1))
     (fun u h=>by simp at h ⊢;have:(R 4 u.tail-2-R 0 u)*R 5 u.tail+R 5 u.tail<=R 4 u.tail*R 5 u.tail:=(by rw[show (R 4 u.tail-2-R 0 u)*R 5 u.tail+R 5 u.tail=(R 4 u.tail-2-R 0 u+1)*R 5 u.tail by ring];exact Nat.mul_le_mul_right _ (by omega));omega)
 uS (uC (uC (uC (uC (uC (u0 uKR (a7 v1 v2 v3 v5 v6 (v7+(v4-1)*v5) (v8+(v4-1)*v5))
   (fun v h=>by simp at h ⊢;have:(R 4 v-1)*R 5 v+R 5 v=R 4 v*R 5 v:=(by conv_rhs=>rw[show R 4 v=(R 4 v-1)+1 by omega,add_mul,one_mul]);omega))
   ubConst0Bus (a2 v2 v3)) ubShl1 (a3 v3 p1 (p1-2)) (fun _ _=>by simp[p1,krL,quadL];omega)) ubShl1 (a3 v3 (p1+2*v3) (p1-1)) (fun _ _=>by simp[p1,krL,quadL];omega))
   ubWireCopy (a1 (p1-2)) (fun _ _=>by simp[p1,krL,quadL];omega)) lp (a8 v1 v2 v3 v4 v5 v6 v7 v8)) (eKit v3 v4 v5) (fun _=>by simp[lp,uL,kitL];omega)
@[simp] lemma ubKitaevDecode_len(v):ubKitaevDecode.len v=kitL (R 3 v) (R 4 v) (R 5 v):=rfl
lemma kdL(al:List (Bool×Bool))(hne:al≠[]):(kitaevDecodeAux al).2.2=al.length+1/\(kitaevDecodeAux al).2.1<2^(kitaevDecodeAux al).2.2:=by
 induction al with
 | nil=>exact absurd rfl hne
 | cons a rest ih=>
  rcases a with ⟨hi,lo⟩;cases rest with
  | nil=>simp only[kitaevDecodeAux,List.length_singleton];refine ⟨trivial,?_⟩;cases hi<;>cases lo<;>decide
  | cons a2 r'=>have ⟨hl,hlt⟩:=ih (by simp);dsimp only[kitaevDecodeAux];refine ⟨by simp[hl],?_⟩;rw[pow_succ];cases kitaevDecodeBit hi lo (kitaevDecodeAux (a2::r')).1<;>simp<;>omega
theorem ubKitaevDecode_sat{b z0 z1 W L K kBus pCos pSin}(hz0:w z0=0)(hz1:w z1=1)(hL':1<=L)(hLW:L+1<W)(hK:2*K<2^W)(hkB:V w W kBus=K)(h:SB w b (ubKitaevDecode.code [b,z0,z1,W,L,K,kBus,pCos,pSin])):
    V w W (b+kitL W L K-W-2)=kitaevDecode L (fun j=>∑ i:Fin K,if w (pCos+j.val*K+i.val)=0 then 1 else 0) (fun j=>∑ i:Fin K,if w (pSin+j.val*K+i.val)=0 then 1 else 0) K:=by
 have hh:HB w b _:=⟨h⟩;dsimp only[ubKitaevDecode,uS] at hh
 have ⟨hh,h5⟩:=hs hh;have ⟨hh,h4⟩:=hs hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3 h4 h5
 have hW:1<=W:=(by omega);set p1:=b+krL W K
 let Q:Fin L->Bool×Bool:=fun j=>quadrantBits (∑ i:Fin K,if w (pCos+j.val*K+i.val)=0 then 1 else 0) (∑ i:Fin K,if w (pSin+j.val*K+i.val)=0 then 1 else 0) K
 have ⟨hhi0,hlo0⟩:=uKR_sat hz0 hz1 hW hK hkB h0';have hz:=ubConst0Bus_sat hz1 h1.val
 have hs1:=rE (p1+2*W) (ubShl1_sat hW h2.val);rw[hz,hhi0] at hs1
 have hs2:=rE (p1+4*W) (ubShl1_sat hW h3.val);rw[hlo0] at hs2
 have hwc0:=wE (p1+5*W+2-1) (ubWireCopy_sat h4.val);rw[hhi0] at hwc0
 have h4lt:4<2^W:=by have:2^3<=2^W:=Nat.pow_le_pow_right (by decide) (by omega);omega
 have hy0:V w W (p1+4*W)=quadrantVal (Q ⟨L-1,by omega⟩).1 (Q ⟨L-1,by omega⟩).2:=by
  rw[hs2,hs1];dsimp only[Q,quadrantVal];generalize quadrantBits _ _ K=q0
  cases q0.1<;>cases q0.2<;>simp[mE (by omega:1<2^W),mE (by omega:2<2^W),mE (by omega:3<2^W)]
 rw[show b+(krL W K+W+2*W+2*W+2)=p1+5*W+2 by dsimp[p1];omega] at h5
 have hlp:=hL h5;simp only[nA,nS,nM,nK,vkS,r0,rS] at hlp
 let suf(t:Nat)(ht:t<L):List (Bool×Bool):=List.ofFn fun i:Fin (t+1)=>Q ⟨L-1-t+i.val,by omega⟩
 set pos:Nat->Nat:=fun t=>p1+5*W+2+t*ksL W K
 have hi:∀ (t:Nat)(ht:t<L),let r:=kitaevDecodeAux (suf t ht);V w W (pos t-W-2)=r.2.1/\w (pos t-1)=(if r.1 then 1 else 0):=fun t ht=>by
  induction t with
  | zero=>rw[show suf 0 ht=[Q ⟨L-1,by omega⟩] by simp[suf,List.ofFn_succ]];exact ⟨rE (pos 0-W-2) hy0 (by simp[pos];omega),wE (pos 0-1) hwc0 (by simp[pos])⟩
  | succ t ih=>
   have ⟨hyP,hbP⟩:=ih (by omega)
   have hsuf:suf (t+1) ht=Q ⟨L-2-t,by omega⟩::suf t (by omega):=List.ext_getElem (by simp[suf]) fun i _ _=>by cases i with | zero=>simp only[suf,List.getElem_ofFn,List.getElem_cons_zero];exact congrArg Q (Fin.ext (by dsimp;omega)) | succ j=>simp only[suf,List.getElem_ofFn,List.getElem_cons_succ];exact congrArg Q (Fin.ext (by dsimp;omega))
   have hne:suf t (by omega)≠[]:=(by simp[suf]);set r:=kitaevDecodeAux (suf t (by omega))
   have ⟨hlen,hlt⟩:=kdL (suf t (by omega)) hne;have hl:r.2.2=t+2:=by rw[hlen];simp[suf]
   have:2^(t+2)+2^(t+2)<=2^W:=by rw[<-two_mul,<-pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
   have ht':=hlp t (by omega);simp only[r0,rS,tC] at ht';rw[show p1+5*W+2+t*ksL W K=pos t by rfl,show pos t-(W+2)=pos t-W-2 by omega] at ht'
   have hs:=uKS_sat hz0 hz1 (by omega) hK hkB (by dsimp only[r] at hyP;rw[hyP];rw[hl] at hlt;omega) r.1 hbP ht'
   have haux:∀ (q:Bool×Bool)(l:List (Bool×Bool)),l≠[]->kitaevDecodeAux (q::l)=(let r:=kitaevDecodeAux l;let nb:=kitaevDecodeBit q.1 q.2 r.1;(nb,(if nb then 2^r.2.2 else 0)+r.2.1,r.2.2+1)):=fun q l hl'=>by cases l with | nil=>exact absurd rfl hl' | cons _ _=>rfl
   rw[hsuf,haux _ _ hne];dsimp only;rw[hl,<-hyP]
   exact ⟨rE (pos (t+1)-W-2) hs.1 (by simp[pos,add_mul];omega),wE (pos (t+1)-1) hs.2 (by simp[pos,add_mul];omega)⟩
 have hfin:=(hi (L-1) (by omega)).1;rw[show suf (L-1) (by omega)=List.ofFn Q from List.ext_getElem (by simp[suf];omega) fun i _ _=>by simp only[suf,List.getElem_ofFn];exact congrArg Q (Fin.ext (by dsimp;omega))] at hfin
 exact rE (b+kitL W L K-W-2) hfin (by simp[pos,kitL,p1];omega)
def cfExtractStep(Q a X:Nat)(st:Nat×Nat×Nat×Nat×Nat):Nat×Nat×Nat×Nat×Nat:=
 let (r0,r1,qp,qc,cand):=st
 if r1=0 then st else
  let qn:=min (min ((r0/r1)*qc) (Q+1)+qp) (Q+1)
  let cand':=if 1<qn/\qn<X/\qn % 2=0 then let pw:=a^(qn/2) % X;if 1<pw then let g:=(pw-1).gcd X;if 1<g/\g<X then g else cand else cand else cand
  (r1,r0 % r1,qc,qn,cand')
def cfExtractFn(steps y Q a X:Nat):Nat:=((cfExtractStep Q a X)^[steps] (y,Q,1,0,0)).2.2.2.2
def ecQ(w:NE):NE:=32*w+7+eDm w+eSm w
def cqL(W:Nat):Nat:=32*W+7+dmL W+smL W
@[simp] lemma vcQ(w v):(ecQ w).val v=cqL (w.val v):=rfl
def ecC(w:NE):NE:=74*w+30+eMp w+eGcd w
def ccL(W:Nat):Nat:=74*W+30+mpL W+gcdL W
@[simp] lemma vcC(w v):(ecC w).val v=ccL (w.val v):=rfl
def ecS(w:NE):NE:=ecQ w+ecC w+40*w+2
def csL(W:Nat):Nat:=cqL W+ccL W+40*W+2
@[simp] lemma vcS(w v):(ecS w).val v=csL (w.val v):=rfl
def eCf(w:NE):NE:=23*w+2+2*w*ecS w
def cfL(W:Nat):Nat:=23*W+2+2*W*csL W
@[simp] lemma vCf(w v):(eCf w).val v=cfL (w.val v):=rfl
def uCQ:UB P35 (R 0):=
 let p2:=v0+3*v3+3+eDm v3;let p3:=p2+eSm v3
 uS (uC (uC (uC (u0 ubZeroTest (a3 v1 v3 v6)) ubDivMod (a4 v2 v3 v5 v6)) ubSatMul (a6 v1 v2 v3 (p2-2*v3) v8 v4) (fun _ h=>by simp[p2,dmL] at h ⊢;omega))
   ubSatAdd (a6 v1 v2 v3 (p3-v3) v7 v4) (fun _ h=>by simp[p3,p2,smL] at h ⊢;omega)) (ecQ v3) (fun _=>by simp[cqL];omega)
@[simp] lemma uCQ_len(v):uCQ.len v=cqL (R 3 v):=rfl
lemma uCQ_sat{b z0 z1 W cap r0 r1 qp qc}(hz0:w z0=0)(hz1:w z1=1)(hcap:2*V w W cap<2^W)(hqp:V w W qp<=V w W cap)(hr1b:V w W r1<=V w W cap)(h:HB w b (uCQ.code [b,z0,z1,W,cap,r0,r1,qp,qc])):
    w (b+3*W+1)=(if V w W r1=0 then 0 else 1)/\(0<V w W r1->V w W (b+3*W+3+dmL W-W)=V w W r0 % V w W r1/\V w W (b+cqL W-W)=min (min ((V w W r0/V w W r1)*V w W qc) (V w W cap)+V w W qp) (V w W cap)):=by
 dsimp only[uCQ,uS] at h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3
 refine ⟨(ubZeroTest_sat hz0 h0'.val).1,fun hr1p=>?_⟩
 have ⟨hq,hrem⟩:=ubDivMod_sat hz1 hr1p (by omega) h1.val;have hq:=rE (b+3*W+3+dmL W-2*W) hq (by dsimp[dmL];omega);have hrem:=rE (b+3*W+3+dmL W-W) hrem (by dsimp[dmL];omega)
 have hqq:=rE (b+3*W+3+dmL W+smL W-W) (ubSatMul_sat hz0 hz1 hcap h2.val) (by dsimp[smL];omega);rw[hq] at hqq
 have hqn:=rE (b+cqL W-W) (ubSatAdd_sat hz0 hz1 (by have:V w W (b+3*W+3+dmL W+smL W-W)<=V w W cap:=(by rw[hqq];exact mR _ _);omega) h3.val) (by dsimp[cqL];omega)
 rw[hqq] at hqn;exact ⟨hrem,hqn⟩
def uCC:UB P34 (R 0):=
 let p5:=v0+26*v3+7+eMp v3;let p6:=v0+38*v3+10+eMp v3;let p7:=v0+50*v3+12+eMp v3;let p8:=v0+50*v3+12+eMp v3+eGcd v3
 let p9:=v0+62*v3+15+eMp v3+eGcd v3;let p10:=v0+74*v3+18+eMp v3+eGcd v3;let p11:=v0+74*v3+24+eMp v3+eGcd v3
 let sA:=uC (uC (uC (uC (uC (u0 ubLt (a4 v2 v3 v6 v7)) ubLt (a4 v2 v3 v7 v5)) ubEven (a1 v7)) ubShr1 (a3 v1 v3 v7)) ubModPow (a6 v1 v2 v3 v4 (v0+25*v3+7) v5)) ubLt (a4 v2 v3 v6 (p5-v3)) (fun _ h=>by simp[p5,mpL] at h ⊢;omega)
 uS (uC (uC (uC (uC (uC (uC sA ubSub (a4 v2 v3 (p5-v3) v6) (fun _ h=>by simp[sA,p5,mpL] at h ⊢;omega))
   ubGcdAndInv (a5 v1 v2 v3 (p7-v3) v5) (fun _ h=>by simp[sA,p7] at h ⊢;omega))
   ubLt (a4 v2 v3 v6 (p8-4*v3)) (fun _ h=>by simp[sA,p8,gcdL] at h ⊢;omega))
   ubLt (a4 v2 v3 (p8-4*v3) v5) (fun _ h=>by simp[sA,p8,gcdL] at h ⊢;omega))
   uA4 (a4 (v0+12*v3+2) (v0+24*v3+5) (v0+24*v3+6) (p6-1)) (fun _ _=>by simp[sA,p6];omega))
   uA4 (a4 (p11-1) (p9-1) (p10-1) (p10-1)) (fun _ _=>by simp[sA,p11,p10,p9];omega)) (ecC v3) (fun _=>by simp[sA,ccL];omega)
@[simp] lemma uCC_len(v):uCC.len v=ccL (R 3 v):=rfl
lemma uCC_sat{b z0 z1 W a X one qn}(hz0:w z0=0)(hz1:w z1=1)(hX1:1<V w W X)(hX:2*V w W X<=2^W)(h1b:V w W one=1)(h:HB w b (uCC.code [b,z0,z1,W,a,X,one,qn])):
    let pw:=V w W a^(V w W qn/2) % V w W X;let g:=(pw-1).gcd (V w W X);let gP:=b+50*W+12+mpL W+gcdL W-4*W
    (w (b+ccL W-1)=1↔1<V w W qn/\V w W qn<V w W X/\V w W qn % 2=0/\1<pw/\1<g/\g<V w W X)/\(1<pw->V w W gP=g):=by
 have hW:=wP hX1;dsimp only[uCC,uS] at h
 have ⟨h,h11⟩:=hs h;have ⟨h,h10⟩:=hs h;have ⟨h,h9⟩:=hs h;have ⟨h,h8⟩:=hs h;have ⟨h,h7⟩:=hs h;have ⟨h,h6⟩:=hs h;have ⟨h,h5⟩:=hs h;have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h
 simp only[uC_len,u0_len,ubLt_len,ubEven_len,ubShr1_len,ubModPow_len,ubSub_len,ubGcdAndInv_len,uA4_len,nA,nS,nM,nK,vMp,vGcd,r0,rS] at h0' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
 have c1:=ubLt_sat hz1 h0'.val;rw[h1b] at c1;have c2:=wE (b+24*W+5) (ubLt_sat hz1 h1.val);have c3:=wE (b+24*W+6) (ubEven_sat (W:=W) hW h2.val)
 have hsh:=rE (b+25*W+7) (ubShr1_sat hz0 h3.val)
 have hpw:=rE (b+26*W+7+mpL W-W) (ubModPow_sat hz0 hz1 hX1 hX h4.val) (by dsimp[mpL];omega);rw[hsh] at hpw
 have c4:=wE (b+38*W+10+mpL W-1) (ubLt_sat hz1 h5.val);rw[h1b,hpw] at c4
 have hsub:=(ubSub_sat hz1 h6.val).2;rw[h1b,hpw] at hsub
 have hg:=rE (b+50*W+12+mpL W+gcdL W-4*W) (ubGcdAndInv_sat hz0 hz1 hX1 hX h7.val).1 (by dsimp[gcdL];omega)
 have c5:=wE (b+62*W+15+mpL W+gcdL W-1) (ubLt_sat hz1 h8.val);rw[h1b] at c5
 have c6:=wE (b+74*W+18+mpL W+gcdL W-1) (ubLt_sat hz1 h9.val)
 have ha1:=wE (b+74*W+24+mpL W+gcdL W-1) (uA4_sat h10.val);have hok:=wE (b+ccL W-1) (uA4_sat h11.val) (by dsimp[ccL];omega)
 have hgeq:1<V w W a^(V w W qn/2) % V w W X->V w W (b+50*W+12+mpL W+gcdL W-4*W)=(V w W a^(V w W qn/2) % V w W X-1).gcd (V w W X):=fun h1p=>by rw[hg,rE (b+50*W+12+mpL W-W) (hsub (by omega))]
 refine ⟨?_,hgeq⟩;rw[hok,ha1,c1,c2,c3,c4,c5,c6];simp only[f1]
 exact ⟨fun ⟨⟨a1,a2,a3,a4⟩,a5,a6,_⟩=>by rw[hgeq a4] at a5 a6;exact ⟨a1,a2,a3,a4,a5,a6⟩,fun ⟨a1,a2,a3,a4,a5,a6⟩=>by rw[hgeq a4];exact ⟨⟨a1,a2,a3,a4⟩,a5,a6,a6⟩⟩
def uCS:UB (fun v=>P35 v/\B 9 3 v/\B 10 3 v/\B 11 3 v/\B 12 3 v) (R 0):=
 let p1:=v0+ecQ v3;let p2:=p1+ecC v3
 let mp:=uMP (P:=fun v=>T 2 v/\T 3 v/\B 4 1 v/\B 5 1 v/\B 6 1 v/\B 7 1 v/\B 8 1 v/\B 9 1 v/\B 10 1 v/\B 11 1 v) [(v2,v5,v4),(v2,v9,v5),(v2,v7,v6),(v2,v10,v7),(v3,v11,v8)]
 uS (uC (uC (uC (u0 uCQ (a8 v1 v2 v3 v6 v8 v9 v10 v11)) uCC (a7 v1 v2 v3 v4 v5 v7 (p1-v3)) (fun _ h=>by simp[p1,cqL] at h ⊢;omega))
   ubAnd (a2 (v0+3*v3+1) (p2-1)) (fun _ _=>by simp[p2,p1,cqL,ccL];omega))
   mp (a11 v3 (v0+3*v3+1) (p2+1) v8 v9 v10 v11 v12 (v0+3*v3+3+eDm v3-v3) (p1-v3) (p1+50*v3+12+eMp v3+eGcd v3-4*v3)) (fun _ h=>by simp[p2,p1,cqL,ccL,dmL,gcdL] at h ⊢;omega)) (ecS v3) (fun _=>by simp[mp,csL];omega)
@[simp] lemma uCS_len(v):uCS.len v=csL (R 3 v):=rfl
lemma uCS_sat{b z0 z1 W a X cap one r0 r1 qp qc cand Q}(hz0:w z0=0)(hz1:w z1=1)(hX1:1<V w W X)(hX:2*V w W X<=2^W)(hcapE:V w W cap=Q+1)(hcap:2*(Q+1)<2^W)(h1b:V w W one=1)(hr1b:V w W r1<=Q)(hqp:V w W qp<=Q+1)
    (h:HB w b (uCS.code [b,z0,z1,W,a,X,cap,one,r0,r1,qp,qc,cand])):
    let e:=b+csL W-5*W;(V w W e,V w W (e+W),V w W (e+2*W),V w W (e+3*W),V w W (e+4*W))=cfExtractStep Q (V w W a) (V w W X) (V w W r0,V w W r1,V w W qp,V w W qc,V w W cand):=by
 dsimp only[uCS,uS] at h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3
 have ⟨hnz,hqS⟩:=uCQ_sat hz0 hz1 (by rw[hcapE];omega) (by rw[hcapE];omega) (by rw[hcapE];omega) h0'
 have ⟨hok,hgeq⟩:=uCC_sat hz0 hz1 hX1 hX h1b h1;have hhit:=wE (b+cqL W+ccL W+1) (ubAnd_sat h2.val);set e:=b+csL W-5*W
 have m0:=mpA 0 e h3 (e:=by simp[e,csL];omega);have m1:=mpA 1 (e+W) h3 (e:=by simp[e,csL];omega);have m2:=mpA 2 (e+2*W) h3 (e:=by simp[e,csL];omega)
 have m3:=mpA 3 (e+3*W) h3 (e:=by simp[e,csL];omega);have m4:=mpA 4 (e+4*W) h3 (e:=by simp[e,csL];omega);simp at m0 m1 m2 m3 m4;dsimp only[cfExtractStep]
 by_cases hz:V w W r1=0
 · simp only[hz,↓reduceIte] at hnz ⊢;have hh0:w (b+cqL W+ccL W+1)=0:=(by rw[hhit,hnz];simp);simp only[m0,m1,m2,m3,m4,hnz,hh0,hz];simp
 · simp only[hz,↓reduceIte] at hnz ⊢;have ⟨hrem,hqn⟩:=hqS (by omega);rw[hcapE] at hqn
   have hh1:w (b+cqL W+ccL W+1)=w (b+cqL W+ccL W-1):=(by rw[hhit,hnz];simp);simp only[m0,m1,m2,m3,m4,hnz,hh1,hrem,↓reduceIte,hqn]
   have h10:w (b+cqL W+ccL W-1)=1↔_:=hok;rw[hqn] at h10 hgeq;refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
   by_cases hc':w (b+cqL W+ccL W-1)=1
   · have ⟨k1,k2,k3,k4,k5,k6⟩:=h10.mp hc';simp only[hc',↓reduceIte,k1,k2,k3,k4,k5,k6,and_self];exact hgeq k4
   · simp only[hc',↓reduceIte];split_ifs with c1 c2 c3<;>try rfl
     exact absurd (h10.mpr ⟨c1.1,c1.2.1,c1.2.2,c2,c3.1,c3.2⟩) hc'
def ubCFExtract:UB P34 (R 0):=
 let pk:=ubPackList (P:=fun v=>B 2 1 v/\B 3 1 v/\B 4 1 v/\B 5 1 v/\B 6 1 v) [v2,v3,v4,v5,v6]
 let lp:UB (fun v=>P2 v/\5*R 3 v<=R 0 v/\B 4 3 v/\B 5 3 v/\B 6 3 v/\B 7 3 v) (R 0):=uL (2*v3) (ecS v3) uCS (a12 (lf v1) (lf v2) (lf v3) (lf v4) (lf v5) (lf v6) (lf v7) (lf v0+v0*lf (ecS v3)-5*lf v3) (lf v0+v0*lf (ecS v3)-4*lf v3) (lf v0+v0*lf (ecS v3)-3*lf v3) (lf v0+v0*lf (ecS v3)-2*lf v3) (lf v0+v0*lf (ecS v3)-lf v3))
 uS (uC (uC (uC (uC (u0 ubPow2Bus (a4 v1 v2 v3 0)) ubConst0Bus (a2 v2 v3)) ubAdd (a4 v1 v3 v5 v0)) pk (a6 v3 v4 v5 v0 (v0+v3) (v0+v3))) lp (a7 v1 v2 v3 v6 v7 (v0+12*v3+2) v0) (fun _ h=>by simp[pk] at h ⊢;omega)) (eCf v3) (fun _=>by simp[pk,lp,uL,cfL];omega)
@[simp] lemma ubCFExtract_len(v):ubCFExtract.len v=cfL (R 3 v):=rfl
theorem ubCFExtract_sat{b z0 z1 W y Q a X}(hz0:w z0=0)(hz1:w z1=1)(hX1:1<V w W X)(hX:2*V w W X<=2^W)(hQcap:2*(V w W Q+1)<2^W)(h:SB w b (ubCFExtract.code [b,z0,z1,W,y,Q,a,X])):
    V w W (b+cfL W-W)=cfExtractFn (2*W) (V w W y) (V w W Q) (V w W a) (V w W X):=by
 have hW:=wP hX1;have hh:HB w b _:=⟨h⟩;dsimp only[ubCFExtract,uS] at hh
 have ⟨hh,h4⟩:=hs hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3 h4
 have h1b:=ubPow2Bus_sat hz0 hz1 h0'.val;simp[show 0<W by omega] at h1b;have h0b:=ubConst0Bus_sat hz1 h1.val
 have hcap:=rE (b+12*W+2) (ubAdd_sat hz0 h2.val).1;rw[h1b,mE (by omega)] at hcap
 rw[show b+(W+W+(11*W+2)+10*W)=b+23*W+2 by omega] at h4
 have hlp:=hL h4;simp only[nA,nS,nM,nK,vcS,r0,rS] at hlp;set pos:Nat->Nat:=fun t=>b+23*W+2+t*csL W-5*W
 have hi:∀ t ≤ 2*W,(V w W (pos t),V w W (pos t+W),V w W (pos t+2*W),V w W (pos t+3*W),V w W (pos t+4*W))=(cfExtractStep (V w W Q) (V w W a) (V w W X))^[t] (V w W y,V w W Q,1,0,0)/\V w W (pos t+W)<=V w W Q/\V w W (pos t+2*W)<=V w W Q+1/\V w W (pos t+3*W)<=V w W Q+1:=fun t ht=>by
  induction t with
  | zero=>
   have p0:=pkA 0 (pos 0) h3 (e:=by simp[pos];omega);have p1:=pkA 1 (pos 0+W) h3 (e:=by simp[pos];omega);have p2:=pkA 2 (pos 0+2*W) h3 (e:=by simp[pos];omega)
   have p3:=pkA 3 (pos 0+3*W) h3 (e:=by simp[pos];omega);have p4:=pkA 4 (pos 0+4*W) h3 (e:=by simp[pos];omega);simp at p0 p1 p2 p3 p4
   rw[p0,p1,p2,p3,p4,h1b,h0b];exact ⟨rfl,le_rfl,by omega,by omega⟩
  | succ t ih=>
   have ⟨heq,hr1,hqp,hqc⟩:=ih (by omega);have ht':=hlp t (by omega);simp only[r0,rS,tC] at ht'
   have hp:b+23*W+2+t*csL W=pos t+5*W:=(by simp[pos];omega);rw[hp] at ht'
   simp only[show pos t+5*W-5*W=pos t by omega,show pos t+5*W-4*W=pos t+W by omega,show pos t+5*W-3*W=pos t+2*W by omega,show pos t+5*W-2*W=pos t+3*W by omega,show pos t+5*W-W=pos t+4*W by omega] at ht'
   have hs:=uCS_sat hz0 hz1 hX1 hX hcap hQcap h1b hr1 hqp ht'
   rw[show pos t+5*W+csL W-5*W=pos (t+1) by simp[pos,add_mul];omega] at hs
   refine ⟨by rw[hs,heq,Function.iterate_succ_apply'],?_⟩
   have h1':=congrArg (fun x=>x.2.1) hs;have h2':=congrArg (fun x=>x.2.2.1) hs;have h3':=congrArg (fun x=>x.2.2.2.1) hs
   dsimp only[cfExtractStep] at h1' h2' h3';rw[h1',h2',h3'];by_cases hz:V w W (pos t+W)=0
   · simp[hz,hqp,hqc]
   · simp only[hz,↓reduceIte];exact ⟨le_trans (le_of_lt (mL _ (by omega))) hr1,hqc,mR _ _⟩
 exact rE (b+cfL W-W) (congrArg (fun x=>x.2.2.2.2) (hi (2*W) le_rfl).1) (by simp[pos,cfL];omega)
def efS(w:NE):NE:=eDm w+27*w+18
def fsL(W:Nat):Nat:=dmL W+27*W+18
@[simp] lemma vfS(w v):(efS w).val v=fsL (w.val v):=rfl
def eFv(w s:NE):NE:=17*w+14+s*efS w
def fvL(W S:Nat):Nat:=17*W+14+S*fsL W
@[simp] lemma vFv(w s v):(eFv w s).val v=fvL (w.val v) (s.val v):=rfl
def uVS:UB (fun v=>1<=R 3 v/\P34 v/\T 8 v) (R 0):=
 let p4:=v0+24*v3+6+eDm v3;let p5:=v0+27*v3+9+eDm v3;let p6:=v0+27*v3+15+eDm v3
 uS (uC (uC (uC (uC (uC (uC (u0 ubNot (a1 (v7+(v3-1)))) ubLt (a4 v2 v3 v6 v7)) ubLe (a4 v2 v3 v7 v4)) ubDivMod (a4 v2 v3 v5 v7))
   ubZeroTest (a3 v1 v3 (p4-v3)) (fun _ h=>by simp[p4,dmL] at h ⊢;omega)) uA4 (a4 v0 (v0+12*v3+3) (v0+22*v3+5) (p5-1)) (fun _ _=>by simp[p5];omega))
   ubOr (a2 v8 (p6-1)) (fun _ h=>by simp[p6] at h ⊢;omega)) (efS v3) (fun _=>by simp[fsL];omega)
@[simp] lemma uVS_len(v):uVS.len v=fsL (R 3 v):=rfl
lemma uVS_sat{b z0 z1 W M N one d acc}(hz0:w z0=0)(hz1:w z1=1)(hW:1<=W)(h1b:V w W one=1)(h:HB w b (uVS.code [b,z0,z1,W,M,N,one,d,acc])):
    w (b+fsL W-1)=1↔w acc=1\/(2*V w W d<2^W/\1<V w W d/\V w W d<=V w W M/\V w W N % V w W d=0):=by
 dsimp only[uVS,uS] at h;have ⟨h,h6⟩:=hs h;have ⟨h,h5⟩:=hs h;have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h;simp at h0' h1 h2 h3 h4 h5 h6
 have hhi:=ubNot_sat h0'.val;have hg1:=wE (b+12*W+3) (ubLt_sat hz1 h1.val);rw[h1b] at hg1
 have hlM:=wE (b+22*W+5) (ubLe_sat hz1 h2.val);have hrz:=wE (b+27*W+8+dmL W) (ubZeroTest_sat hz0 h4.val).2
 have hand:=wE (b+27*W+14+dmL W) (uA4_sat h5.val);have hor:=wE (b+fsL W-1) (ubOr_sat h6.val) (by dsimp[fsL];omega)
 have hhi1:w b=1↔2*V w W d<2^W:=by rw[<-readNat_top_bit_zero hW,hhi];generalize w (d+(W-1))=c;fin_cases c<;>simp
 have hdv:1<V w W d->2*V w W d<2^W->V w W (b+24*W+6+dmL W-W)=V w W N % V w W d:=fun h1 h2=>rE (b+24*W+6+dmL W-W) (ubDivMod_sat hz1 (by omega) (by omega) h3.val).2 (by dsimp[dmL];omega)
 rw[hor,f1];exact ⟨fun h=>h.imp_right fun hh=>by rw[hand,f1] at hh;have h2d:=hhi1.mp hh.1;have hd1:1<V w W d:=(by rw[hg1,f1] at hh;exact hh.2.1);have hdM:V w W d<=V w W M:=(by rw[hlM,f1] at hh;exact hh.2.2.1);exact ⟨h2d,hd1,hdM,by rw[hrz,hdv hd1 h2d,f1] at hh;exact hh.2.2.2⟩,
  fun h=>h.imp_right fun ⟨h2d,hd1,hdM,hm⟩=>by rw[hand,f1];exact ⟨hhi1.mpr h2d,by simp[hg1,hd1],by simp[hlM,hdM],by simp[hrz,hdv hd1 h2d,hm]⟩⟩
def ubFinalVerify:UB (fun v=>P2 v/\1<=R 3 v/\B 5 3 v/\B 6 3 v/\R 7 v+R 4 v*R 3 v<=R 0 v) (R 0):=
 let lp:UB (fun v=>P2 v/\1<=R 3 v/\1<=R 0 v/\B 5 3 v/\B 6 3 v/\B 7 3 v/\R 8 v+R 4 v*R 3 v<=R 0 v) (R 0):=
   uL v4 (efS v3) uVS (a8 (lf v1) (lf v2) (lf v3) (lf v5) (lf v6) (lf v7) (lf v8+v0*lf v3) (lf v0+v0*lf (efS v3)-1))
     (fun u h=>by simp at h ⊢;have:R 0 u*R 3 u.tail+R 3 u.tail<=R 4 u.tail*R 3 u.tail:=(by rw[show R 0 u*R 3 u.tail+R 3 u.tail=(R 0 u+1)*R 3 u.tail by ring];exact Nat.mul_le_mul_right _ (by omega));omega)
 uS (uC (uC (uC (uC (uC (uC (uC (uC (u0 ubPow2Bus (a4 v1 v2 v3 0)) ubPow2Bus (a4 v1 v2 v3 1)) ubZeroTest (a3 v1 v3 v6)) ubLe (a4 v2 v3 (v0+v3) v5))
   ubAnd (a2 (v0+5*v3+2) (v0+15*v3+4))) ubWireCopy (a1 v1)) lp (a8 v1 v2 v3 v4 v5 v6 v0 v7))
   ubAnd (a2 (v0+5*v3+1) (v0+17*v3+8+v4*efS v3)) (fun _ _=>by simp[lp,uL];omega)) ubOr (a2 (v0+17*v3+6) (v0+17*v3+10+v4*efS v3)) (fun _ _=>by simp[lp,uL];omega)) (eFv v3 v4) (fun _=>by simp[lp,uL,fvL];omega)
@[simp] lemma ubFinalVerify_len(v):ubFinalVerify.len v=fvL (R 3 v) (R 4 v):=rfl
theorem ubFinalVerify_sat{b z0 z1 W S M N slots}(hz0:w z0=0)(hz1:w z1=1)(hW:2<=W)(h:SB w b (ubFinalVerify.code [b,z0,z1,W,S,M,N,slots])):
    (w (b+fvL W S-1)=1->(V w W N=0/\2<=V w W M)\/(0<V w W N/\∃ j<S,1<V w W (slots+j*W)/\V w W (slots+j*W)<=V w W M/\V w W N % V w W (slots+j*W)=0))/\
    (2*V w W N<2^W->((V w W N=0/\2<=V w W M)\/(0<V w W N/\∃ j<S,1<V w W (slots+j*W)/\V w W (slots+j*W)<=V w W M/\V w W N % V w W (slots+j*W)=0))->w (b+fvL W S-1)=1):=by
 let G j:=1<V w W (slots+j*W)/\V w W (slots+j*W)<=V w W M/\V w W N % V w W (slots+j*W)=0
 have hh:HB w b _:=⟨h⟩;dsimp only[ubFinalVerify,uS] at hh
 have ⟨hh,h8⟩:=hs hh;have ⟨hh,h7⟩:=hs hh;have ⟨hh,h6⟩:=hs hh;have ⟨hh,h5⟩:=hs hh;have ⟨hh,h4⟩:=hs hh;have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh;simp at h0' h1 h2 h3 h4 h5 h6;simp[uL] at h7 h8
 have h1b:=ubPow2Bus_sat hz0 hz1 h0'.val;simp[show 0<W by omega] at h1b;have h2b:=ubPow2Bus_sat hz0 hz1 h1.val;simp[show 1<W by omega] at h2b
 have ⟨hnNz,hnZ⟩:=ubZeroTest_sat hz0 h2.val;have hnNz:=wE (b+5*W+1) hnNz;have hnZ:=wE (b+5*W+2) hnZ
 have hm2:=wE (b+15*W+4) (ubLe_sat hz1 h3.val);rw[h2b] at hm2
 have hzc:=wE (b+17*W+6) (ubAnd_sat h4.val);rw[hnZ,hm2] at hzc;have ha0:=wE (b+17*W+8) (ubWireCopy_sat h5.val);rw[hz0] at ha0
 rw[show b+(W+W+(3*W+3)+(12*W+2)+2+2)=b+17*W+9 by omega] at h6
 have hlp:=hL h6;simp only[nA,nS,nM,nK,vfS,r0,rS] at hlp
 have hi:∀ t ≤ S,w (b+17*W+8+t*fsL W)=1↔∃ j<t,2*V w W (slots+j*W)<2^W/\G j:=fun t ht=>by
  induction t with
  | zero=>simp[ha0]
  | succ t ih=>
   have ht':=hlp t (by omega);simp only[r0,rS,tC] at ht';rw[show b+17*W+9+t*fsL W-1=b+17*W+8+t*fsL W by omega] at ht'
   have hs:=uVS_sat hz0 hz1 (by omega) h1b ht';rw[show b+17*W+9+t*fsL W+fsL W-1=b+17*W+8+(t+1)*fsL W by rw[add_mul,one_mul];omega,ih (by omega)] at hs
   rw[hs];exact ⟨fun h=>h.elim (fun ⟨j,hj,p⟩=>⟨j,by omega,p⟩) (fun p=>⟨t,Nat.lt_succ_self t,p⟩),fun ⟨j,hj,p⟩=>if h:j<t then Or.inl ⟨j,h,p⟩ else Or.inr (by rwa[show t=j by omega])⟩
 have hf:=hi S le_rfl;have hnz:=wE (b+17*W+10+S*fsL W) (ubAnd_sat h7.val)
 have hout:=wE (b+fvL W S-1) (ubOr_sat h8.val) (by dsimp[fvL];omega);rw[hzc,hnz] at hout
 have hiff:w (b+fvL W S-1)=1↔(V w W N=0/\2<=V w W M)\/(0<V w W N/\∃ j<S,2*V w W (slots+j*W)<2^W/\G j):=by
  rw[hout,hnNz,<-hf];by_cases hN:V w W N=0<;>by_cases hM:2<=V w W M<;>generalize w (b+17*W+8+S*fsL W)=a<;>fin_cases a<;>simp[hN,hM]<;>omega
 refine ⟨fun h1'=>by rcases hiff.mp h1' with h0|⟨hNp,j,hj,_,hg⟩;exact Or.inl h0;exact Or.inr ⟨hNp,j,hj,hg⟩,fun h2N hc=>hiff.mpr ?_⟩
 exact hc.imp_right fun ⟨hNp,j,hj,h1,hM,hm⟩=>⟨hNp,j,hj,by have:=Nat.le_of_dvd hNp (Nat.dvd_of_mod_eq_zero hm);omega,h1,hM,hm⟩
end
end Phase3
namespace Phase4
open PEqualBQP PEqualBQP.UniformLanguages
open Phase1 hiding W
open Phase1.Infra hiding UB
open Phase1.Lang hiding read acc pS
open Phase3
lemma q33:Phase3.quadrantBits=Phase2.quadrantBits:=rfl
lemma p3_quadrantVal_eq:Phase3.quadrantVal=Phase2.quadrantVal:=rfl
lemma p3_kitaevDecodeBit_eq:Phase3.kitaevDecodeBit=Phase2.kitaevDecodeBit:=rfl
lemma q13 (l:List (Bool × Bool)) :
   Phase3.kitaevDecodeAux l=Phase2.kitaevDecodeAux l:=by
 induction l with
 | nil=>rfl
 | cons a rest ih=>
   rcases a with ⟨hi,lo⟩
   cases rest with
   | nil=>rfl
   | cons a2 r'=>dsimp only[Phase3.kitaevDecodeAux,Phase2.kitaevDecodeAux];rw[ih];rfl
lemma q36 (L:ℕ) (C S:Fin L->ℕ) (K:ℕ) :
   Phase3.kitaevDecode L C S K=Phase2.kitaevDecode L C S K:=by
 dsimp only[Phase3.kitaevDecode,Phase2.kitaevDecode]
 rw[q13,q33]
lemma p3_cfExtractStep_eq:Phase3.cfExtractStep=Phase2.cfExtractStep:=rfl
lemma q46:Phase3.cfExtractFn=Phase2.cfExtractFn:=rfl
abbrev dv2 (x:NE):NE:=⟨fun v=>x.val v / 2,x.ok.div2⟩
@[simp] lemma nD2 (x:NE) (v):(dv2 x).val v=x.val v / 2:=rfl
lemma z31 {w:ℕ} (gs:List RawQGate) (h₁ h₂:QValid w gs) :
   toQGateList gs h₁=toQGateList gs h₂:=rfl
lemma z67 {w:ℕ} {g₁ g₂:List RawQGate} (e:g₁=g₂) (h₁:QValid w g₁) (h₂:QValid w g₂) :
   toQGateList g₁ h₁=toQGateList g₂ h₂:=toQGateList_eq e h₁ h₂
lemma z22 {w:ℕ} (u v:List RawQGate) (h:QValid w (u ++ v)) :
   toQGateList (u ++ v) h =
     toQGateList u (fun g hg=>h g (List.mem_append_left _ hg)) ++
     toQGateList v (fun g hg=>h g (List.mem_append_right _ hg)):=toQGateList_append u v h
lemma z33 {w b:ℕ} (gs:NCode) (hp:Holds Prior b gs) (hf:b+gs.length<=w)
   (hv:QValid w (toRaw b gs)) :
   toQGateList (toRaw b gs) hv=(toNands b gs hp hf).map QGate.rnand:=
 toQGateList_toRaw gs hp hf hv
lemma q96 {w b:ℕ} (gs:NCode) (hp:Holds Prior b gs) (hf:b+gs.length<=w)
   (hv:QValid w (toRaw b gs).reverse) :
   toQGateList (toRaw b gs).reverse hv=(toNands b gs hp hf).reverse.map QGate.rnand:=
 toQGateList_toRaw_rev gs hp hf hv
lemma ws_out {w b m:ℕ} (f:Fin m->Fin 2) (x:Bits w) (q:Fin w) (hq:q.val<b\/b+m<=q.val) :
   writeSlice b m f x q=x q:=writeSlice_outside f x q hq
lemma z62 {w b m a:ℕ} (x:Bits w) (q:Fin w) (hq:q.val<b\/b+m<=q.val) :
   writeNat b m a x q=x q:=writeSlice_outside _ x q hq
lemma rs_ws {w b m:ℕ} (hf:b+m<=w) (f:Fin m->Fin 2) (x:Bits w) :
   readSlice (writeSlice b m f x) b m=f:=readSlice_writeSlice hf f x
lemma bd_prob {w:ℕ} (E:Bits w->Prop) [DecidablePred E]
   (Act:Fin w->Prop) [DecidablePred Act] (gs:List (QGate w)) (ψ:Amp w)
   (h:CleanAct Act gs ψ) :
   probEvent E (runQ gs ψ)=∑ x:Bits w,Complex.normSq (ψ x)*probEvent E (runQ gs (ket x)):=
 block_diag_prob E Act gs ψ h
lemma bd_prob_le {w:ℕ} (E:Bits w->Prop) [DecidablePred E]
   (Act:Fin w->Prop) [DecidablePred Act] (gs:List (QGate w)) (ψ:Amp w)
   (P:Bits w->Prop) [DecidablePred P] (p:ℝ) (h:CleanAct Act gs ψ)
   (hb:∀ x,ψ x≠0->probEvent E (runQ gs (ket x))<=if P x then p else 0) :
   probEvent E (runQ gs ψ)<=p*probEvent P ψ:=
 block_diag_prob_le E Act gs ψ P p h hb
lemma bd_prob_zero {w:ℕ} (E:Bits w->Prop) [DecidablePred E]
   (Act:Fin w->Prop) [DecidablePred Act] (gs:List (QGate w)) (ψ:Amp w)
   (h:CleanAct Act gs ψ) (hz:∀ x,ψ x≠0->probEvent E (runQ gs (ket x))=0) :
   probEvent E (runQ gs ψ)=0:=
 block_diag_prob_zero E Act gs ψ h hz
lemma q41 {w b:ℕ} (gs:NCode) (hp:Holds Prior b gs) (hf:b+gs.length<=w)
   (ψ:Amp w) (E:Bits w->Prop) [DecidablePred E]
   (hc:∀ x:Bits w,ψ x≠0->∀ q:Fin w,b<=q.val->q.val<b+gs.length->x q=0) :
   probEvent E (runQ ((toNands b gs hp hf).map QGate.rnand) ψ) =
     probEvent (fun x=>E (runNand (toNands b gs hp hf) x)) ψ:=
 block_diag_prob_classical gs hp hf ψ E hc
lemma q50 {w:ℕ} (Act:ℕ->Prop) (gs:List RawQGate) (hv:QValid w gs)
   (hact:∀ g ∈ gs,g.WritesTo Act) :
   ∀ qg ∈ toQGateList gs hv,PreservesCtrl (fun q=>¬ Act q.val) qg:=
 toQGateList_preservesCtrl Act gs hv hact
lemma q91 {w:ℕ} (E:Bits w->Prop) [DecidablePred E] (ψ:Amp w) :
   probEvent E ψ+probEvent (fun y=>¬ E y) ψ=∑ y:Bits w,Complex.normSq (ψ y):=
 probEvent_add_compl E ψ
lemma pe_mono {w:ℕ} {E₁ E₂:Bits w->Prop} [DecidablePred E₁] [DecidablePred E₂]
   (h:∀ y,E₁ y->E₂ y) (ψ:Amp w):probEvent E₁ ψ<=probEvent E₂ ψ:=
 probEvent_mono h ψ
lemma pe_ket {w:ℕ} (E:Bits w->Prop) [DecidablePred E] (x:Bits w) :
   probEvent E (ket x)=if E x then 1 else 0:=probEvent_ket E x
lemma z24 {w:ℕ} (E:Bits w->Prop) [DecidablePred E] (ψ:Amp w) :
   0<=probEvent E ψ:=probEvent_nonneg E ψ
def q97 (lo hi:ℕ) (gs:NCode):Prop:=
 ∀ g ∈ gs,(g.1<lo\/hi<=g.1)/\(g.2<lo\/hi<=g.2)
lemma q32 {lo hi:ℕ} {u v:NCode}
   (hu:q97 lo hi u) (hv:q97 lo hi v):q97 lo hi (u ++ v):=
 fun g hg=>(List.mem_append.mp hg).elim (hu g) (hv g)
lemma q4 {lo hi k:ℕ} {f:ℕ->NCode}
   (hf:∀ i<k,q97 lo hi (f i)):q97 lo hi ((List.range k).flatMap f):=by
 intro g hg
 obtain⟨i,hi',hgi⟩:=List.mem_flatMap.mp hg
 exact hf i (List.mem_range.mp hi') g hgi
lemma q26 {P:Env->Prop} {gs:List (NE × NE)} {hP} {lo hi:ℕ} {v:Env}
   (h:∀ p ∈ gs,(p.1.val v<lo\/hi<=p.1.val v)/\(p.2.val v<lo\/hi<=p.2.val v)) :
   q97 lo hi ((ubGates (P:=P) gs hP).code v):=by
 intro g hg
 obtain⟨p,hp,rfl⟩:=List.mem_map.mp hg
 exact h p hp
lemma q69 {P:Env->Prop} {B:UB P (R 0)} {l:NE} {he} {lo hi:ℕ} {v:Env}
   (h:q97 lo hi (B.code v)):q97 lo hi ((uS B l he).code v):=h
lemma q72 {P Q:Env->Prop} {B:UB Q (R 0)} {a:NEnv} {hQ} {lo hi:ℕ} {v:Env}
   (h:q97 lo hi (B.code (R 0 v :: a.fn v))) :
   q97 lo hi ((u0 (P:=P) B a hQ).code v):=h
lemma q79 {P Q:Env->Prop} {B1:UB P (R 0)} {B2:UB Q (R 0)} {a:NEnv} {hQ} {lo hi:ℕ} {v:Env}
   (h1:q97 lo hi (B1.code v))
   (h2:q97 lo hi (B2.code ((R 0 v+B1.len v) :: a.fn v))) :
   q97 lo hi ((uC B1 B2 a hQ).code v):=
 q32 h1 h2
lemma q70 {P Q:Env->Prop} {k s:NE} {B:UB Q (R 0)} {a:NEnv} {hQ hl} {lo hi:ℕ} {v:Env}
   (h:∀ i<k.val v,q97 lo hi (B.code ((R 0 v+i*s.val v) :: a.fn (i :: v)))) :
   q97 lo hi ((uL (P:=P) k s B a hQ hl).code v):=
 q4 h
lemma q65 {P:Env->Prop} {wN idx:NE} {hP} {lo hi b:ℕ} {v:Env}
   (h:∀ i<wN.val (b :: v),idx.val (i :: b :: v)<lo\/hi<=idx.val (i :: b :: v)) :
   q97 lo hi ((uNB (P:=P) wN idx hP).code (b :: v)):=
 q69 (q70 fun i hi'=>q26 fun p hp=>by
   simp only[List.mem_singleton] at hp;subst hp
   have:=h i hi';exact⟨this,this⟩)
lemma q18 {lo hi b W a:ℕ} (ha:a+W<=lo\/hi<=a) :
   q97 lo hi (ubBitNot.code [b,W,a]):=
 q65 fun i hi'=>by
   simp only[nA,r0,rS,List.tail_cons] at hi' ⊢;omega
lemma q60 {P:Env->Prop} {wN idx:NE} {hP} {lo hi b:ℕ} {v:Env}
   (hb:hi<=b)
   (h:∀ i<wN.val (b :: v),idx.val (i :: b :: v)<lo\/hi<=idx.val (i :: b :: v)) :
   q97 lo hi ((uMB (P:=P) wN idx hP).code (b :: v)):=
 q69 (q79 (q65 h) (q18 (Or.inr hb)))
lemma q39 {lo hi b W c x y:ℕ} (hb:hi<=b)
   (hc:c<lo\/hi<=c) (hx:x+W<=lo\/hi<=x) (hy:y+W<=lo\/hi<=y) :
   q97 lo hi (ubMux.code [b,W,c,x,y]):=by
 dsimp only[ubMux]
 refine q69 (q79 (q70 fun i hi'=>q26 fun p hp=>?_) ?_)
 . simp only[r0,rS] at hi'
   simp only[List.mem_cons,List.not_mem_nil,or_false] at hp
   rcases hp with rfl | rfl | rfl | rfl <;>
     (simp only[nA,nK,r0,rS,List.tail_cons];omega)
 . dsimp only[ubPack]
   exact q60 (by simp[uL];omega) fun i hi'=>by
     simp only[nA,nM,nK,r0,rS,List.tail_cons] at hi' ⊢;omega
lemma q34 {lo hi b W x y cin:ℕ} (hb:hi<=b)
   (hx:x+W<=lo\/hi<=x) (hy:y+W<=lo\/hi<=y) (hc:cin<lo\/hi<=cin) :
   q97 lo hi (ubAddC.code [b,W,x,y,cin]):=by
 dsimp only[ubAddC]
 refine q69 (q79 (q79 (q72 (q26 fun p hp=>?_))
   (q70 fun i hi'=>q26 fun p hp=>?_)) ?_)
 . simp only[List.mem_cons,List.not_mem_nil,or_false] at hp
   rcases hp with rfl | rfl <;> (simp only[r0,rS];omega)
 . simp only[r0,rS] at hi'
   simp only[List.mem_cons,List.not_mem_nil,or_false] at hp
   rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
     (simp only[nA,nS,nM,nK,u0_len,ubWireCopy_len,r0,rS,List.tail_cons];omega)
 . dsimp only[ubPack]
   exact q60 (by simp[uL];omega) fun i hi'=>by
     simp only[nA,nM,nK,r0,rS,List.tail_cons] at hi' ⊢;omega
lemma q47 {lo hi b z1 W x y:ℕ} (hb:hi<=b)
   (hz1:z1<lo\/hi<=z1) (hx:x+W<=lo\/hi<=x) (hy:y+W<=lo\/hi<=y) :
   q97 lo hi (ubSub.code [b,z1,W,x,y]):=by
 dsimp only[ubSub]
 exact q69 (q79 (q72 (q18 hy))
   (q34 (by simp;omega) hx (Or.inr hb) hz1))
lemma q19 {lo hi b z0 z1 W x y X:ℕ} (hb:hi<=b)
   (hz0:z0<lo\/hi<=z0) (hz1:z1<lo\/hi<=z1)
   (hx:x+W<=lo\/hi<=x) (hy:y+W<=lo\/hi<=y) (hX:X+W<=lo\/hi<=X) :
   q97 lo hi (ubModAdd.code [b,z0,z1,W,x,y,X]):=by
 dsimp only[ubModAdd,uAC]
 refine q69 (q79 (q79 (q72 ?_) ?_) ?_)
 . dsimp only[ubAdd]
   exact q69 (q72 (q34 hb hx hy hz0))
 . exact q47 (by simp;omega) hz1 (Or.inr (by simp;omega)) hX
 . exact q39 (by simp;omega) (Or.inr (by simp;omega))
     (Or.inr (by simp;omega)) (Or.inr (by simp;omega))
lemma q20 {lo hi b z0 z1 W x y X:ℕ} (hb:hi<=b)
   (hz0:z0<lo\/hi<=z0) (hz1:z1<lo\/hi<=z1)
   (hx:x+W<=lo\/hi<=x) (hy:y+W<=lo\/hi<=y) (hX:X+W<=lo\/hi<=X) :
   q97 lo hi (ubModMul.code [b,z0,z1,W,x,y,X]):=by
 dsimp only[ubModMul]
 refine q69 (q79 (q72 ?_) ?_)
 . dsimp only[ubConst0Bus]
   exact q65 fun _ _=>by simpa using hz1
 . dsimp only[uFL]
   refine q70 fun i hi'=>?_
   simp only[r0,rS] at hi'
   dsimp only[uFS]
   refine q69 (q79 (q79 (q72 ?_) ?_) ?_)
   . exact q19 (by simp;omega) hz0 hz1
       (Or.inr (by simp;omega)) (Or.inr (by simp;omega)) hX
   . exact q19 (by simp;omega) hz0 hz1
       (Or.inr (by simp;omega)) hx hX
   . exact q39 (by simp;omega)
       (by simp only[nA,nS,nK,r0,rS,List.tail_cons];omega)
       (Or.inr (by simp;omega)) (Or.inr (by simp;omega))
lemma q5 {lo hi b z0 z1 W c m z X:ℕ} (hb:hi<=b)
   (hz0:z0<lo\/hi<=z0) (hz1:z1<lo\/hi<=z1) (hc:c<lo\/hi<=c)
   (hm:m+W<=lo\/hi<=m) (hz:z+W<=lo\/hi<=z) (hX:X+W<=lo\/hi<=X) :
   q97 lo hi (ubCtrlModMul.code [b,z0,z1,W,c,m,z,X]):=by
 dsimp only[ubCtrlModMul]
 refine q69 (q79 (q79 (q79 (q72 ?_) ?_) ?_) ?_)
 . exact q20 hb hz0 hz1 hm hz hX
 . dsimp only[ubLt]
   refine q69 (q79 (q47 (by simp;omega) hz1 hz hX) ?_)
   dsimp only[ubNot]
   exact q26 fun p hp=>by
     simp only[List.mem_singleton] at hp;subst hp
     simp only[nA,nM,nK,r0,rS];omega
 . dsimp only[ubAnd]
   exact q26 fun p hp=>by
     simp only[List.mem_cons,List.not_mem_nil,or_false] at hp
     rcases hp with rfl | rfl <;> (simp only[nA,nM,nK,r0,rS];omega)
 . exact q39 (by simp;omega) (Or.inr (by simp;omega))
     (Or.inr (by simp[mmL];omega)) hz
lemma q17 {w lo hi b:ℕ} {gs:NCode}
   (hp:Holds Prior b gs) (hf:b+gs.length<=w) (hb:hi<=b)
   (ho:q97 lo hi gs):NandDisjoint lo hi (toNands (w:=w) b gs hp hf):=by
 induction gs generalizing b with
 | nil=>intro _ h;cases h
 | cons g gs ih=>
   rcases hp with ⟨hgp,hr⟩
   intro ng hng
   rcases List.mem_cons.mp hng with rfl | hng
   . have ⟨h1,h2⟩:=ho g List.mem_cons_self
     exact⟨by show ¬(lo<=g.1/\g.1<hi);omega,
            by show ¬(lo<=g.2/\g.2<hi);omega,
            by show ¬(lo<=b/\b<hi);omega⟩
   . exact ih hr (by simp at hf;omega) (by omega)
       (fun x hx=>ho x (List.mem_cons_of_mem _ hx)) ng hng
lemma q27 {w:ℕ->Fin 2} {b z0 z1 W c m z X:ℕ}
   (hz1:w z1=1) (hX0:V w W X=0)
   (h:SB w b (ubCtrlModMul.code [b,z0,z1,W,c,m,z,X])) :
   V w W (b+mmL W+17*W+5)=V w W z:=by
 have hh:HB w b _:=⟨h⟩
 dsimp only[ubCtrlModMul,uS] at hh
 have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨_,h1⟩:=h0c hh
 simp at h1 h2 h3
 have hlt:=ubLt_sat hz1 h1.val;rw[hX0] at hlt
 have ha:=wE (b+mmL W+12*W+4) (ubAnd_sat h2.val)
 have hm:=rE (b+mmL W+17*W+5) (ubMux_sat h3.val)
 simp only[Nat.not_lt_zero,↓reduceIte] at hlt
 rw[hlt,mul_zero] at ha;rw[hm,ha];rfl
def z13 (X m mInv:ℕ):Prop:=
 (1<X->m<X/\mInv<X/\(m*mInv) % X=1)/\(X<=1->m=0/\mInv=0)
def z77 (W:ℕ):ℕ:=mmL W+(18*W+5)
def eCmm (w:NE):NE:=eMm w+(18*w+5)
@[simp] lemma vCmm (w v):(eCmm w).val v=z77 (w.val v):=rfl
def benL (W:ℕ):ℕ:=4*z77 W+4*W
def eBen (w:NE):NE:=4*eCmm w+4*w
@[simp] lemma vBen (w v):(eBen w).val v=benL (w.val v):=rfl
def z61:UB (fun v=>P2 v/\T 4 v/\B 5 3 v/\B 7 3 v/\B 9 3 v) (R 0):=
 u0 ubCtrlModMul (a7 v1 v2 v3 v4 v5 v7 v9)
def z54:UB (fun v=>P2 v/\T 4 v/\B 6 3 v/\B 8 3 v/\B 9 3 v) (R 0):=
 u0 ubCtrlModMul (a7 v1 v2 v3 v4 v6 v8 v9)
def z29:QBlock:=
 let oE:NE:=v0+eMm v3+17*v3+5
 qBennett z61 z54 oE.val oE.val v7.val v8.val v3.val oE.ok oE.ok v7.ok v8.ok v3.ok
lemma q88 (v:Env):z29.len v=benL (R 3 v):=by
 dsimp only[z29,qBennett,qSeq,qUBlock,qUBlockRev,qCnotCopy,z61,z54,u0]
 simp only[ubCtrlModMul_len,benL,z77,r0,rS]
 omega
lemma q35 (sB z0 z1 W c m z X:ℕ)
   (hz0:z0<sB) (hz1:z1<sB) (hc:c<sB)
   (hm:m+W<=sB) (hz:z+W<=sB) (hX:X+W<=sB) :
   Holds Prior sB (ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]):=
 ubCtrlModMul.prior [sB,z0,z1,W,c,m,z,X] (by simp[P2,T,B];omega)
lemma q77 {w sB z0 z1 W c m mInv z z' X:ℕ}
   (hsB:sB+z77 W<=w) (hz0:z0<sB) (hz1:z1<sB) (hc:c<sB)
   (hm:m+W<=sB) (hmi:mInv+W<=sB) (hz:z+W<=sB) (hz':z'+W<=sB)
   (hX:X+W<=sB) :
   QValid w (z29.gates [sB,z0,z1,W,c,m,mInv,z,z',X]):=by
 have hpF:=q35 sB z0 z1 W c m z X hz0 hz1 hc hm hz hX
 have hpI:=q35 sB z0 z1 W c mInv z' X hz0 hz1 hc hmi hz' hX
 have hfF:sB+(ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]).length<=w:=by
   rw[ubCtrlModMul.len_eq];simpa[z77] using hsB
 have hfI:sB+(ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X]).length<=w:=by
   rw[ubCtrlModMul.len_eq];simpa[z77] using hsB
 have hvF:=qValid_toRaw (w:=w) _ hpF hfF
 have hvI:=qValid_toRaw (w:=w) _ hpI hfI
 have ho:sB+mmL W+17*W+5+W<=w:=by dsimp[z77] at hsB;omega
 have h1:=qValid_cnotCopy (w:=w) ho (by omega:z'+W<=w)
 have h2:=qValid_cnotCopy (w:=w) ho (by omega:z+W<=w)
 have h3:=qValid_cnotCopy (w:=w) (by omega:z'+W<=w) (by omega:z+W<=w)
 have h4:=qValid_cnotCopy (w:=w) (by omega:z+W<=w) (by omega:z'+W<=w)
 intro g hg
 simp only[z29,qBennett,qSeq,qUBlock,qUBlockRev,qCnotCopy,z61,z54,u0,
   List.mem_append,List.mem_reverse,nA,nM,nK,vMm,r0,rS] at hg
 rcases hg with ((h | h) | h) | (((h | h) | h) | (h | h))
 . exact hvF g h
 . exact h1 g h
 . exact hvF g h
 . exact hvI g h
 . exact h2 g h
 . exact hvI g h
 . exact h3 g h
 . exact h4 g h
lemma q45 {sB z0 z1 W c m mInv z z' X:ℕ} {Act:ℕ->Prop}
   (hZ:∀ k,z<=k->k<z+W->Act k)
   (hZ':∀ k,z'<=k->k<z'+W->Act k)
   (hS:∀ k,sB<=k->k<sB+z77 W->Act k) :
   ∀ g ∈ z29.gates [sB,z0,z1,W,c,m,mInv,z,z',X],g.WritesTo Act:=by
 have hWcn:∀ s d m',(∀ k,d<=k->k<d+m'->Act k) ->
     ∀ g ∈ rawCnotCopy s d m',g.WritesTo Act:=fun s d m' hd g hg=>by
   obtain⟨i,hi,rfl⟩:=List.mem_map.mp hg
   exact hd (d+i) (by omega) (by rw[List.mem_range] at hi;omega)
 have hlF:(ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]).length=z77 W:=
   ubCtrlModMul.len_eq _
 have hlI:(ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X]).length=z77 W:=
   ubCtrlModMul.len_eq _
 intro g hg
 simp only[z29,qBennett,qSeq,qUBlock,qUBlockRev,qCnotCopy,z61,z54,u0,
   List.mem_append,List.mem_reverse,nA,nM,nK,vMm,r0,rS] at hg
 rcases hg with ((h | h) | h) | (((h | h) | h) | (h | h))
 . exact toRaw_writesTo _ Act (fun k h1 h2=>hS k h1 (by omega)) g h
 . exact hWcn _ _ _ hZ' g h
 . exact toRaw_writesTo _ Act (fun k h1 h2=>hS k h1 (by omega)) g h
 . exact toRaw_writesTo _ Act (fun k h1 h2=>hS k h1 (by omega)) g h
 . exact hWcn _ _ _ hZ g h
 . exact toRaw_writesTo _ Act (fun k h1 h2=>hS k h1 (by omega)) g h
 . exact hWcn _ _ _ hZ g h
 . exact hWcn _ _ _ hZ' g h
lemma q28 {w₁ w₂:ℕ->Fin 2} {b₁ b₂ m:ℕ}
   (h:∀ i<m,w₁ (b₁+i)=w₂ (b₂+i)) :
   readNat w₁ b₁ m=readNat w₂ b₂ m:=by
 induction m generalizing b₁ b₂ with
 | zero=>rfl
 | succ m ih=>
   rw[readNat,readNat,show w₁ b₁=w₂ b₂ from by simpa using h 0 (Nat.zero_lt_succ m),
       ih (b₁:=b₁+1) (b₂:=b₂+1)
         (fun i hi=>by simpa[add_assoc,add_comm 1 i] using h (i+1) (by omega))]
lemma q2 {w b₁ b₂ m:ℕ} {x y:Bits w}
   (h:readSlice x b₁ m=readSlice y b₂ m) :
   readBus x b₁ m=readBus y b₂ m:=
 q28 fun i hi=>congrFun h ⟨i,hi⟩
lemma q8 {w b₁ b₂ m:ℕ} {x y:Bits w}
   (h:readBus x b₁ m=readBus y b₂ m) :
   readSlice x b₁ m=readSlice y b₂ m:=by
 funext ⟨i,hi⟩
 have h1:=readNat_bit (liftBits x) b₁ m i hi
 have h2:=readNat_bit (liftBits y) b₂ m i hi
 change readNat (liftBits x) b₁ m=readNat (liftBits y) b₂ m at h
 rw[h] at h1
 exact Fin.ext (h1.symm.trans h2)
lemma q66 {w:ℕ} (sB z0 z1 W c m z X:ℕ)
   (hsB:sB+z77 W<=w) (hz0:z0<sB) (hz1:z1<sB) (hc:c<sB)
   (hm:m+W<=sB) (hz:z+W<=sB) (hX:X+W<=sB)
   (x:Bits w) (hx0:x ⟨z0,by omega⟩=0) (hx1:x ⟨z1,by omega⟩=1)
   (h2X:2*readBus x X W<=2 ^ W)
   (hgm:(1<readBus x X W->readBus x m W<readBus x X W) /\
          (readBus x X W=1->readBus x m W=0)) :
   let hp:=q35 sB z0 z1 W c m z X hz0 hz1 hc hm hz hX
   let hf:sB+(ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]).length<=w:=by
     rw[ubCtrlModMul.len_eq];simpa[z77] using hsB
   let y:=runNand (toNands sB (ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]) hp hf) x
   readBus y (sB+mmL W+17*W+5) W =
     if x ⟨c,by omega⟩=1/\readBus x z W<readBus x X W then
       (readBus x m W*readBus x z W) % readBus x X W
     else readBus x z W:=by
 intro hp hf y
 have hsat:=toNands_runNand_satB (w:=w) _ hp hf x
 have hO:∀ q:Fin w,q.val<sB->y q=x q:=fun q hq=>
   toNands_runNand_outside _ hp hf x q (Or.inl hq)
 have hL:∀ k<sB,liftBits y k=liftBits x k:=fun k hk=>by
   rw[liftBits_lt y (by omega),liftBits_lt x (by omega)];exact hO ⟨k,by omega⟩ hk
 have hB:∀ a,a+W<=sB->V (liftBits y) W a=readBus x a W:=fun a ha=>
   readNat_congr fun i hi=>hL (a+i) (by omega)
 have hy0:liftBits y z0=0:=by rw[hL z0 hz0,liftBits_lt x (by omega)];exact hx0
 have hy1:liftBits y z1=1:=by rw[hL z1 hz1,liftBits_lt x (by omega)];exact hx1
 have hyc:liftBits y c=x ⟨c,by omega⟩:=by rw[hL c hc,liftBits_lt x (by omega)]
 have hXm:=hB X hX;have hzm:=hB z hz;have hmm:=hB m hm
 rcases Nat.lt_trichotomy (readBus x X W) 1 with hX0 | hX1 | hXgt
 . have hX0':readBus x X W=0:=by omega
   have hr:=q27 hy1 (by rw[hXm,hX0']) hsat
   change readBus y (sB+mmL W+17*W+5) W=V (liftBits y) W z at hr
   rw[hr,hzm,hX0'];simp
 . have hm0:readBus x m W=0:=hgm.2 hX1
   have hr:=ubCtrlModMul_sat hy0 hy1 (by rw[hmm,hXm,hm0,hX1];omega)
     (by rw[hXm];exact h2X) hsat
   change readBus y (sB+mmL W+17*W+5) W=_ at hr
   rw[hr,hyc,hzm,hXm,hmm]
 . have hr:=ubCtrlModMul_sat hy0 hy1 (by rw[hmm,hXm];exact hgm.1 hXgt)
     (by rw[hXm];exact h2X) hsat
   change readBus y (sB+mmL W+17*W+5) W=_ at hr
   rw[hr,hyc,hzm,hXm,hmm]
theorem q95 {w sB z0 z1 W c m mInv z z' X:ℕ}
   (hsB:sB+z77 W<=w) (hz'sB:z'+W<=sB)
   (hz0:z0<z') (hz1:z1<z') (hc:c<z')
   (hm:m+W<=z') (hmi:mInv+W<=z') (hz:z+W<=z') (hX:X+W<=z')
   (hcz:c<z\/z+W<=c) (_hmz:m+W<=z\/z+W<=m)
   (hmiz:mInv+W<=z\/z+W<=mInv) (hXz:X+W<=z\/z+W<=X)
   (hz0z:z0<z\/z+W<=z0) (hz1z:z1<z\/z+W<=z1)
   (hv:QValid w (z29.gates [sB,z0,z1,W,c,m,mInv,z,z',X]))
   (x:Bits w)
   (hx0:x ⟨z0,by omega⟩=0) (hx1:x ⟨z1,by omega⟩=1)
   (hcz':∀ q:Fin w,z'<=q.val->q.val<z'+W->x q=0)
   (hcsB:∀ q:Fin w,sB<=q.val->q.val<sB+z77 W->x q=0)
   (h2X:2*readBus x X W<=2 ^ W)
   (hgm:z13 (readBus x X W) (readBus x m W) (readBus x mInv W)) :
   runQ (toQGateList (z29.gates [sB,z0,z1,W,c,m,mInv,z,z',X]) hv) (ket x) =
     ket (writeNat z W
       (if x ⟨c,by omega⟩=1/\readBus x z W<readBus x X W then
         (readBus x m W*readBus x z W) % readBus x X W
        else readBus x z W) x):=by
 have hpF:=q35 sB z0 z1 W c m z X (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega)
 have hpI:=q35 sB z0 z1 W c mInv z' X (by omega) (by omega) (by omega)
   (by omega) hz'sB (by omega)
 have hfF:sB+(ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]).length<=w:=by
   rw[ubCtrlModMul.len_eq];simpa[z77] using hsB
 have hfI:sB+(ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X]).length<=w:=by
   rw[ubCtrlModMul.len_eq];simpa[z77] using hsB
 let Cf:=toNands (w:=w) sB (ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]) hpF hfF
 let Ci:=toNands (w:=w) sB (ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X]) hpI hfI
 let oF:=sB+mmL W+17*W+5
 have hoFw:oF+W<=w:=by dsimp[oF,z77] at hsB ⊢;omega
 have hdF:NandDisjoint z' (z'+W) Cf:=
   q17 hpF hfF hz'sB
     (q5 hz'sB (Or.inl hz0) (Or.inl hz1) (Or.inl hc)
       (Or.inl hm) (Or.inl hz) (Or.inl hX))
 have hdI:NandDisjoint z (z+W) Ci:=
   q17 hpI hfI (by omega)
     (q5 (by omega) hz0z hz1z hcz hmiz (Or.inr hz) hXz)
 have hid:∀ g ∈ Ci,¬(z'<=g.dst.val/\g.dst.val<z'+W):=fun g hg=>by
   have:=(toNands_dst_range _ hpI hfI g hg).1;omega
 have hcf:∀ g ∈ Cf,x g.dst=0:=fun g hg=>by
   have ⟨h1,h2⟩:=toNands_dst_range _ hpF hfF g hg
   rw[ubCtrlModMul.len_eq] at h2;exact hcsB g.dst h1 h2
 have hci:∀ g ∈ Ci,x g.dst=0:=fun g hg=>by
   have ⟨h1,h2⟩:=toNands_dst_range _ hpI hfI g hg
   rw[ubCtrlModMul.len_eq] at h2;exact hcsB g.dst h1 h2
 have hfVal:readBus (runNand Cf x) oF W =
     if x ⟨c,by omega⟩=1/\readBus x z W<readBus x X W then
       (readBus x m W*readBus x z W) % readBus x X W
     else readBus x z W:=
   q66 sB z0 z1 W c m z X hsB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
     x hx0 hx1 h2X ⟨fun h=>(hgm.1 h).1,fun h=>(hgm.2 (by omega)).1⟩
 let x1:=writeSlice z' W (readSlice (runNand Cf x) oF W) x
 have hx1_out:∀ k (hk:k<z'),x1 ⟨k,by omega⟩=x ⟨k,by omega⟩:=fun k hk=>
   ws_out _ x ⟨k,by omega⟩ (Or.inl hk)
 have hx1_bus:∀ a,a+W<=z'->readBus x1 a W=readBus x a W:=fun a ha=>
   readNat_congr fun i hi=>by
     rw[liftBits_lt x1 (by omega),liftBits_lt x (by omega)];exact hx1_out (a+i) (by omega)
 have hx1_z':readBus x1 z' W=readBus (runNand Cf x) oF W:=
   q2 (rs_ws (by omega:z'+W<=w) (readSlice (runNand Cf x) oF W) x)
 have hiVal:readBus (runNand Ci x1) oF W=readBus x z W:=by
   have he:=q66 sB z0 z1 W c mInv z' X hsB (by omega) (by omega) (by omega) (by omega) hz'sB (by omega)
     x1 (by rw[hx1_out z0 hz0];exact hx0) (by rw[hx1_out z1 hz1];exact hx1)
     (by rw[hx1_bus X hX];exact h2X)
     ⟨fun h=>by rw[hx1_bus mInv hmi,hx1_bus X hX];rw[hx1_bus X hX] at h;exact (hgm.1 h).2.1,
      fun h=>by rw[hx1_bus mInv hmi];rw[hx1_bus X hX] at h;exact (hgm.2 (by omega)).2⟩
   rw[hx1_out c hc,hx1_bus X hX,hx1_bus mInv hmi,hx1_z',hfVal] at he
   rw[he]
   by_cases hcond:x ⟨c,by omega⟩=1/\readBus x z W<readBus x X W
   . simp only[hcond]
     rcases Nat.lt_trichotomy (readBus x X W) 1 with hX0 | hX1 | hXgt
     . omega
     . have:readBus x z W=0:=by omega
       rw[this,hX1];simp
     . have hlt:(readBus x m W*readBus x z W) % readBus x X W<readBus x X W:=
         Nat.mod_lt _ (by omega)
       simp only[hlt,and_self,↓reduceIte]
       have hinv:=(hgm.1 hXgt).2.2
       calc (readBus x mInv W*((readBus x m W*readBus x z W) % readBus x X W)) % readBus x X W
           = (readBus x mInv W*(readBus x m W*readBus x z W)) % readBus x X W:=by
             rw[Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod]
         _=((readBus x m W*readBus x mInv W)*readBus x z W) % readBus x X W:=by
             congr 1;ring
         _=readBus x z W:=by
             rw[Nat.mul_mod (readBus x m W*readBus x mInv W),hinv,one_mul,Nat.mod_mod,
                 Nat.mod_eq_of_lt hcond.2]
   . simp only[hcond,↓reduceIte]
 have hinv:readSlice (runNand Ci x1) oF W=readSlice x z W:=
   q8 hiVal
 have hben:=bennett_bijection_ket Cf Ci (toNands_pairwise_dst _ hpF hfF)
   (toNands_pairwise_dst _ hpI hfI) hdF hdI hid (by omega) (by omega) hoFw hoFw
   (Or.inl hz) (Or.inr (by dsimp[oF];omega)) (Or.inr (by dsimp[oF];omega))
   x hcz' hcf hci hinv
 have hgates:toQGateList (z29.gates [sB,z0,z1,W,c,m,mInv,z,z',X]) hv =
     bennettStep Cf oF z' W (qValid_cnotCopy hoFw (by omega)) ++
     (bennettStep Ci oF z W (qValid_cnotCopy hoFw (by omega)) ++
       (toQGateList (rawCnotCopy z' z W) (qValid_cnotCopy (by omega) (by omega)) ++
        toQGateList (rawCnotCopy z z' W) (qValid_cnotCopy (by omega) (by omega)))):=by
   have hraw:z29.gates [sB,z0,z1,W,c,m,mInv,z,z',X] =
       ((toRaw sB (ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]) ++ rawCnotCopy oF z' W) ++
         (toRaw sB (ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X])).reverse) ++
       (((toRaw sB (ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X]) ++ rawCnotCopy oF z W) ++
         (toRaw sB (ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X])).reverse) ++
        (rawCnotCopy z' z W ++ rawCnotCopy z z' W)):=by
     dsimp only[z29,qBennett,qSeq,qUBlock,qUBlockRev,qCnotCopy,z61,z54,u0]
     simp only[nA,nM,nK,vMm,r0,rS]
     rfl
   have hv':QValid w _:=hraw ▸ hv
   rw[z67 hraw hv hv']
   repeat rw[z22]
   rw[z33 (ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]) hpF hfF,
       q96 (ubCtrlModMul.code [sB,z0,z1,W,c,m,z,X]) hpF hfF,
       z33 (ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X]) hpI hfI,
       q96 (ubCtrlModMul.code [sB,z0,z1,W,c,mInv,z',X]) hpI hfI,
       z31 (rawCnotCopy oF z' W) _ (qValid_cnotCopy hoFw (by omega)),
       z31 (rawCnotCopy oF z W) _ (qValid_cnotCopy hoFw (by omega)),
       z31 (rawCnotCopy z' z W) _ (qValid_cnotCopy (by omega) (by omega)),
       z31 (rawCnotCopy z z' W) _ (qValid_cnotCopy (by omega) (by omega))]
   rfl
 rw[hgates,hben]
 congr 1
 rw[← hfVal]
 funext q
 simp only[writeNat,writeSlice]
 split_ifs with hq
 . have hb:=readNat_bit (liftBits (runNand Cf x)) oF W (q.val - z) (by omega)
   rw[liftBits_lt (runNand Cf x) (by omega)] at hb
   change liftBits (runNand Cf x) (oF+(q.val - z))=natBit (readNat (liftBits (runNand Cf x)) oF W) (q.val - z)
   rw[liftBits_lt (runNand Cf x) (by omega)]
   simp only[natBit,hb]
   generalize runNand Cf x ⟨oF+(q.val - z),by omega⟩=bit
   fin_cases bit <;> rfl
 . rfl
def z47 (start len:NE):QBlock:=
 qIter len.val (fun _=>1) len.ok (.const 1) (qH (lf start+v0).val (lf start+v0).ok)
   (fun _ _ _=>rfl)
lemma q99 (start len:NE) (v:Env):(z47 start len).len v=len.val v:=by
 simp[z47,qIter]
lemma q81 (start len:NE) (v:Env) :
   (z47 start len).gates v=(List.range (len.val v)).map (fun i=>RawQGate.H (start.val v+i)):=by
 dsimp only[z47,qIter,qH]
 induction (len.val v) with
 | zero=>rfl
 | succ k ih=>
   simp only[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
     List.append_nil,List.map_append,List.map_cons,List.map_nil] at ih ⊢
   rw[ih];rfl
lemma q80 {w s m:ℕ} (h:s+m<=w) :
   QValid w ((List.range m).map (fun i=>RawQGate.H (s+i))):=by
 intro g hg
 obtain⟨i,hi,rfl⟩:=List.mem_map.mp hg
 rw[List.mem_range] at hi;exact by dsimp[RawQGate.Valid];omega
lemma q58 {s m:ℕ} {Act:ℕ->Prop} (h:∀ k,s<=k->k<s+m->Act k) :
   ∀ g ∈ (List.range m).map (fun i=>RawQGate.H (s+i)),g.WritesTo Act:=by
 intro g hg
 obtain⟨i,hi,rfl⟩:=List.mem_map.mp hg
 rw[List.mem_range] at hi;exact h (s+i) (by omega) (by omega)
lemma q30 {w s m:ℕ} (h:s+m<=w)
   (hv:QValid w ((List.range m).map (fun i=>RawQGate.H (s+i))))
   (x:Bits w) (hz:∀ i (hi:i<m),x ⟨s+i,by omega⟩=0) :
   runQ (toQGateList ((List.range m).map (fun i=>RawQGate.H (s+i))) hv) (ket x) =
     (1 / ((Real.sqrt 2:ℂ) ^ m)) •
       ∑ a ∈ Finset.range (2 ^ m),ket (writeNat s m a x):=by
 induction m with
 | zero=>
   simp only[List.range_zero,List.map_nil,toQGateList,runQ_nil,pow_zero,div_one,one_smul,
     Finset.range_one,Finset.sum_singleton]
   congr 1;funext q;simp[writeNat,writeSlice]
 | succ m ih=>
   have heq:(List.range (m+1)).map (fun i=>RawQGate.H (s+i)) =
       (List.range m).map (fun i=>RawQGate.H (s+i)) ++ [.H (s+m)]:=by
     simp[List.range_succ]
   have hv':QValid w ((List.range m).map (fun i=>RawQGate.H (s+i)) ++ [.H (s+m)]):=heq ▸ hv
   rw[z67 heq hv hv',z22,runQ_append,
       ih (by omega) (fun g hg=>hv' g (List.mem_append_left _ hg)) (fun i hi=>hz i (by omega)),
       runQ_smul,runQ_sum]
   simp only[toQGateList,RawQGate.toQGate,runQ_cons,runQ_nil]
   have hsm:∀ a ∈ Finset.range (2 ^ m),
       writeNat s m a x ⟨s+m,by omega⟩=0:=fun a _=>by
     rw[z62 x ⟨s+m,by omega⟩ (Or.inr (by dsimp;omega))]
     exact hz m (Nat.lt_succ_self m)
   have hstep:∀ a ∈ Finset.range (2 ^ m),
       (QGate.H ⟨s+m,by omega⟩).mat.mulVec (ket (writeNat s m a x)) =
         (1 / (Real.sqrt 2:ℂ)) •
           (ket (writeNat s (m+1) a x)+ket (writeNat s (m+1) (a+2 ^ m) x)):=fun a ha=>by
     rw[QGate.H_ket,hsm a ha];simp only[↓reduceIte,one_smul]
     have ha':=Finset.mem_range.mp ha
     congr 1;congr 1
     . congr 1;funext q
       by_cases hq:q=⟨s+m,by omega⟩
       . subst hq;simp only[Function.update_self,writeNat,writeSlice]
         rw[dite_eq_left (show s<=s+m/\s+m<s+(m+1) by omega)]
         simp only[show s+m - s=m by omega,natBit,Nat.div_eq_of_lt ha',Nat.zero_mod,
           show (0:ℕ)≠1 by decide,↓reduceIte]
       . rw[Function.update_of_ne hq];simp only[writeNat,writeSlice]
         have hqn:q.val≠s+m:=fun e=>hq (Fin.ext e)
         split_ifs with h1 h2 <;> first | rfl | omega
     . congr 1;funext q
       by_cases hq:q=⟨s+m,by omega⟩
       . subst hq;simp only[Function.update_self,writeNat,writeSlice]
         rw[dite_eq_left (show s<=s+m/\s+m<s+(m+1) by omega)]
         simp only[show s+m - s=m by omega,natBit,
           show (a+2 ^ m) / 2 ^ m=1 by rw[Nat.add_div_right _ (Nat.two_pow_pos m),Nat.div_eq_of_lt ha']]
         rfl
       . rw[Function.update_of_ne hq];simp only[writeNat,writeSlice]
         have hqn:q.val≠s+m:=fun e=>hq (Fin.ext e)
         split_ifs with h1 h2
         . simp only[natBit]
           have hlt:q.val - s<m:=by omega
           have hdvd:2 ^ (q.val - s+1) ∣ 2 ^ m:=Nat.pow_dvd_pow 2 (by omega)
           obtain⟨c,hc⟩:=hdvd
           have hmod:((a+2 ^ m) / 2 ^ (q.val - s)) % 2=(a / 2 ^ (q.val - s)) % 2:=by
             rw[hc,pow_succ,mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
                 Nat.add_mul_mod_self_left]
           rw[hmod]
         . omega
         . omega
         . rfl
   have hsum:∑ a ∈ Finset.range (2 ^ m),(QGate.H ⟨s+m,by omega⟩).mat.mulVec (ket (writeNat s m a x)) =
       (1 / (Real.sqrt 2:ℂ)) • ∑ a ∈ Finset.range (2 ^ (m+1)),ket (writeNat s (m+1) a x):=by
     rw[Finset.sum_congr rfl hstep,← Finset.smul_sum,Finset.sum_add_distrib]
     congr 1
     rw[pow_succ',two_mul,Finset.sum_range_add]
     congr 1;exact Finset.sum_congr rfl fun a _=>by rw[add_comm a (2 ^ m)]
   rw[hsum,smul_smul,div_mul_div_comm,one_mul,← pow_succ]
lemma q25 {w:ℕ} (E:Bits w->Prop) [DecidablePred E]
   (gs:List (QGate w)) (x:Bits w) :
   probEvent E (runQ gs (ket x))+probEvent (fun y=>¬ E y) (runQ gs (ket x))=1:=by
 rw[q91,runQ_mass]
 classical simp[ket,apply_ite Complex.normSq]
lemma q57 {w:ℕ} (E:Bits w->Prop) [DecidablePred E]
   (gs:List (QGate w)) (x:Bits w):probEvent E (runQ gs (ket x))<=1:=by
 have h1:=q25 E gs x
 have h2:=z24 (fun y=>¬ E y) (runQ gs (ket x))
 linarith
lemma q6 {w:ℕ} (E:Bits w->Prop) [DecidablePred E]
   (gs:List (QGate w)) (x:Bits w)
   (h:∀ y,runQ gs (ket x) y≠0->E y):probEvent E (runQ gs (ket x))=1:=by
 have h0:probEvent (fun y=>¬ E y) (runQ gs (ket x))=0:=by
   unfold probEvent;refine Finset.sum_eq_zero fun y _=>?_
   by_cases hy:runQ gs (ket x) y=0
   . simp[hy]
   . simp[h y hy]
 linarith [q25 E gs x]
lemma q9 {w s m:ℕ} (h:s+m<=w)
   (hv:QValid w ((List.range m).map (fun i=>RawQGate.H (s+i))))
   (gs:List (QGate w)) (Act:Fin w->Prop) [DecidablePred Act]
   (hAct:∀ g ∈ gs,PreservesCtrl (fun q=>¬ Act q) g)
   (hDisj:∀ i (hi:i<m),¬ Act ⟨s+i,by omega⟩)
   (x:Bits w) (hz:∀ i (hi:i<m),x ⟨s+i,by omega⟩=0)
   (hclean:∀ q:Fin w,Act q->x q=0)
   (E:Bits w->Prop) [DecidablePred E] :
   probEvent E (runQ (toQGateList ((List.range m).map (fun i=>RawQGate.H (s+i))) hv ++ gs) (ket x)) =
     (1 / (2 ^ m:ℝ))*∑ a ∈ Finset.range (2 ^ m),probEvent E (runQ gs (ket (writeNat s m a x))):=by
 rw[runQ_append,q30 h hv x hz]
 set ψH:Amp w:=(1 / (Real.sqrt 2:ℂ) ^ m) • ∑ a ∈ Finset.range (2 ^ m),ket (writeNat s m a x)
 have hψH_at:∀ z:Bits w,ψH z =
     if ∃ a ∈ Finset.range (2 ^ m),z=writeNat s m a x then 1 / (Real.sqrt 2:ℂ) ^ m else 0:=by
   intro z
   simp only[ψH,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
   by_cases hex:∃ a ∈ Finset.range (2 ^ m),z=writeNat s m a x
   . obtain⟨a0,ha0,rfl⟩:=hex
     have huniq:∀ a ∈ Finset.range (2 ^ m),a≠a0->ket (writeNat s m a x) (writeNat s m a0 x)=0:=by
       intro a ha hne
       simp only[ket,ite_eq_right_iff];intro heq
       have hb:=congrArg (fun b=>readBus b s m) heq
       rw[readBus_writeNat h,readBus_writeNat h,Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
           Nat.mod_eq_of_lt (Finset.mem_range.mp ha0)] at hb
       exact absurd hb.symm hne
     rw[Finset.sum_eq_single a0 (fun a ha hne=>huniq a ha hne) (fun hn=>absurd ha0 hn)]
     simp only[ket,↓reduceIte,mul_one];rw[ite_eq_left ⟨a0,ha0,rfl⟩]
   . rw[ite_eq_right hex,Finset.sum_eq_zero,mul_zero]
     intro a ha;simp only[ket];rw[ite_eq_right (fun heq=>hex ⟨a,ha,heq⟩)]
 have hcleanH:CleanAct Act gs ψH:=by
   refine⟨hAct,fun z hz' q hq=>?_⟩
   rw[hψH_at] at hz'
   have hex:∃ a ∈ Finset.range (2 ^ m),z=writeNat s m a x:=by
     by_contra hn;rw[ite_eq_right hn] at hz';exact hz' rfl
   obtain⟨a,_,rfl⟩:=hex
   have hqout:q.val<s\/s+m<=q.val:=by
     by_contra hc;push Not at hc
     have:=hDisj (q.val - s) (by omega)
     have he:(⟨s+(q.val - s),by omega⟩:Fin w)=q:=Fin.ext (by dsimp;omega)
     rw[he] at this;exact this hq
   rw[z62 x q hqout];exact hclean q hq
 rw[bd_prob E Act gs ψH hcleanH]
 have hnorm:Complex.normSq (1 / (Real.sqrt 2:ℂ) ^ m)=1 / (2 ^ m:ℝ):=by
   rw[Complex.normSq_div,Complex.normSq_one,map_pow,Complex.normSq_ofReal,
       Real.mul_self_sqrt (by norm_num:(0:ℝ)<=2)]
 have hinj:∀ a ∈ Finset.range (2 ^ m),∀ b ∈ Finset.range (2 ^ m),
     writeNat s m a x=writeNat s m b x->a=b:=fun a ha b hb heq=>by
   have hrb:=congrArg (fun y=>readBus y s m) heq
   rw[readBus_writeNat h,readBus_writeNat h,Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
       Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at hrb
   exact hrb
 have hsub:∑ z:Bits w,Complex.normSq (ψH z)*probEvent E (runQ gs (ket z)) =
     ∑ z ∈ (Finset.range (2 ^ m)).image (fun a=>writeNat s m a x),
       Complex.normSq (ψH z)*probEvent E (runQ gs (ket z)):=by
   symm;refine Finset.sum_subset (Finset.subset_univ _) fun z _ hnz=>?_
   rw[hψH_at];simp only[Finset.mem_image,not_exists,not_and] at hnz
   have:¬ ∃ a ∈ Finset.range (2 ^ m),z=writeNat s m a x:=fun ⟨a,ha,e⟩=>hnz a ha e.symm
   rw[ite_eq_right this,map_zero,zero_mul]
 rw[hsub,Finset.sum_image hinj,Finset.mul_sum]
 refine Finset.sum_congr rfl fun a ha=>?_
 rw[hψH_at,ite_eq_left ⟨a,ha,rfl⟩,hnorm]
abbrev v13:=vr 13
abbrev v14:=vr 14
abbrev a13 (x y z u t s q p r o m k d):=nc x (a12 y z u t s q p r o m k d)
abbrev a14 (x y z u t s q p r o m k d e):=nc x (a13 y z u t s q p r o m k d e)
def pW (n:ℕ):ℕ:=2*n+16
def pL (n:ℕ):ℕ:=2*n+2
def pLm1 (n:ℕ):ℕ:=2*n+1
def pK (n:ℕ):ℕ:=1024*pL n
def pS (n:ℕ):ℕ:=2*n+2
def z83 (n:ℕ):ℕ:=2*n+1
def pR (n:ℕ):ℕ:=64*(n+1)*(n+1)
def eW (n:NE):NE:=2*n+16
def eL (n:NE):NE:=2*n+2
def eLm1 (n:NE):NE:=2*n+1
def eK (n:NE):NE:=1024*eL n
def eS (n:NE):NE:=2*n+2
def eSm1 (n:NE):NE:=2*n+1
def eR (n:NE):NE:=64*(n+1)*(n+1)
@[simp] lemma vW (n v):(eW n).val v=pW (n.val v):=rfl
@[simp] lemma vL (n v):(eL n).val v=pL (n.val v):=rfl
@[simp] lemma vLm1 (n v):(eLm1 n).val v=pLm1 (n.val v):=rfl
@[simp] lemma vK (n v):(eK n).val v=pK (n.val v):=rfl
@[simp] lemma vS (n v):(eS n).val v=pS (n.val v):=rfl
@[simp] lemma vSm1 (n v):(eSm1 n).val v=z83 (n.val v):=rfl
@[simp] lemma vR (n v):(eR n).val v=pR (n.val v):=rfl
lemma z34 (n:ℕ):2*pK n<2 ^ pW n:=by
 have h1:∀ k,k+1<2 ^ (2*k+4):=fun k=>by
   induction k with
   | zero=>decide
   | succ k ih=>rw[show 2*(k+1)+4=(2*k+4)+2 by omega,pow_add];omega
 have h2:=h1 n
 have h3:2 ^ pW n=4096*2 ^ (2*n+4):=by
   dsimp[pW];rw[show 2*n+16=12+(2*n+4) by omega,pow_add];norm_num
 have h4:2*pK n=4096*(n+1):=by dsimp[pK,pL];ring
 omega
lemma z36 (n:ℕ):2*(2 ^ (pL n+1)+1)<2 ^ pW n:=by
 have h1:2 ^ pW n=4096*2 ^ (2*n+4):=by
   dsimp[pW];rw[show 2*n+16=12+(2*n+4) by omega,pow_add];norm_num
 have h2:2 ^ (pL n+1)=2 ^ (2*n+3):=rfl
 have h3:2 ^ (2*n+4)=2*2 ^ (2*n+3):=by rw[show 2*n+4=(2*n+3)+1 by omega,pow_succ']
 have h4:1<=2 ^ (2*n+3):=Nat.one_le_pow _ _ (by decide)
 omega
lemma q59 {w:ℕ->Fin 2} {b m W:ℕ} (hm:m<=W)
   (hz:∀ i,m<=i->i<W->w (b+i)=0) :
   readNat w b W=readNat w b m:=by
 induction W with
 | zero=>
   have hm0:m=0:=by omega
   subst hm0;rfl
 | succ W ih=>
   by_cases hlt:m<=W
   . rw[readNat_succ_right,hz W hlt (Nat.lt_succ_self W),Fin.val_zero,zero_mul,add_zero]
     exact ih hlt (fun i h1 h2=>hz i h1 (by omega))
   . have hmW:m=W+1:=by omega
     subst hmW;rfl
def eHdr (w k sm1:NE):NE:=9*w+1+k*(12*w+2)+2*(sm1+3)*w
def hdrL (W K Sm1:ℕ):ℕ:=9*W+1+K*(12*W+2)+2*(Sm1+3)*W
@[simp] lemma vHdr (w k sm1 v):(eHdr w k sm1).val v=hdrL (w.val v) (k.val v) (sm1.val v):=rfl
def z37:UB (fun v=>R 1 v<=R 0 v/\R 2 v<R 0 v) (R 0):=
 let uM:UB (fun v=>R 1 v<=R 0 v/\R 2 v<R 0 v) (R 0):=
   uMB v3 (cd v0 (dv2 (lf v1)) v0 (lf v2)) (fun _ h=>by simp at h ⊢;split_ifs <;> omega)
 let uN:UB (fun v=>R 1 v<=R 0 v/\R 2 v<R 0 v) (R 0):=
   uMB v3 (cd v0 (lf v1 - dv2 (lf v1)) (dv2 (lf v1)+v0) (lf v2)) (fun _ h=>by simp at h ⊢;split_ifs <;> omega)
 let sA:=uC (uC (uC (uC (uC (uC (uC (u0 ubConst1 (a1 v2))
   uM (a6 v1 v2 v3 v4 v5 v6) (fun _ h=>by simp at h ⊢;omega))
   uN (a6 v1 v2 v3 v4 v5 v6) (fun _ h=>by simp[uM,uMB] at h ⊢;omega))
   ubConst0Bus (a2 v0 v3) (fun _ _=>by simp[uM,uN,uMB]))
   ubPow2Bus (a4 v2 v0 v3 0) (fun _ h=>by simp[uM,uN,uMB] at h ⊢;omega))
   ubPow2Bus (a4 v2 v0 v3 1) (fun _ h=>by simp[uM,uN,uMB] at h ⊢;omega))
   ubPow2Bus (a4 v2 v0 v3 (v4+1)) (fun _ h=>by simp[uM,uN,uMB] at h ⊢;omega))
   ubConstBus (a3 v0 v3 v5) (fun _ _=>by simp[uM,uN,uMB])
 let p0:NE:=v0+1+9*v3+v5*(12*v3+2)
 let lp1:UB (fun v=>R 1 v+R 2 v<=R 0 v) (R 0):=
   uL v3 v2 ubBitNot (a2 (lf v2) (lf v1)) (fun _ h=>by simp at h ⊢;omega)
 uS (uC (uC (uC (uC (uC sA
   ubBitNot (a2 v3 (v0+1+3*v3)) (fun _ _=>by simp[sA,uM,uN,uMB];omega))
   lp1 (a3 (v0+1+5*v3) v3 v6) (fun _ _=>by simp[sA,uM,uN,uMB];omega))
   ubBitNot (a2 v3 (v0+1+5*v3)) (fun _ _=>by simp[sA,uM,uN,uMB,lp1,uL];omega))
   ubBitNot (a2 v3 (v0+1+4*v3)) (fun _ _=>by simp[sA,uM,uN,uMB,lp1,uL];omega))
   ubBitNot (a2 ((v6+3)*v3) p0) (fun v _=>by
     simp only[B,uC_len,u0_len,ubConst1_len,ubConst0Bus_len,ubPow2Bus_len,ubConstBus_len,
       ubBitNot_len,sA,uM,uN,uMB,uS_len,lp1,uL,p0,nA,nM,nK,r0,rS]
     have:(R 6 v+3)*R 3 v=R 3 v+R 6 v*R 3 v+R 3 v+R 3 v:=by ring
     omega))
   (eHdr v3 v5 v6) (fun v=>by
     simp only[uC_len,u0_len,ubConst1_len,ubConst0Bus_len,ubPow2Bus_len,ubConstBus_len,
       ubBitNot_len,sA,uM,uN,uMB,uS_len,lp1,uL,eHdr,nA,nM,nK,r0,rS]
     ring)
@[simp] lemma ubHeader_len (v):z37.len v=hdrL (R 3 v) (R 5 v) (R 6 v):=rfl
lemma q90 {w:ℕ->Fin 2} {b n z0 W L K Sm1:ℕ}
   (hz0:w z0=0) (hnW:n<=W) (hLW:L+1<W) (hKW:K<2 ^ W)
   (word:Word) (hln:word.length=n)
   (hin:∀ i (hi:i<n),w i=if word[i]'(by omega) then 1 else 0)
   (h:SB w b (z37.code [b,n,z0,W,L,K,Sm1])) :
   let initS:=b+hdrL W K Sm1 - (Sm1+3)*W
   w b=1 /\
   V w W (b+1+W)=toNatWord (word.take (n / 2)) /\
   V w W (b+1+3*W)=toNatWord (word.drop (n / 2)) /\
   V w W (b+1+4*W)=0 /\
   V w W (b+1+5*W)=1 /\
   V w W (b+1+6*W)=2 /\
   V w W (b+1+7*W)=2 ^ (L+1) /\
   V w W (b+1+8*W+K*(12*W+2))=K /\
   V w W initS=toNatWord (word.drop (n / 2)) /\
   (∀ j,1<=j->j<Sm1+1->V w W (initS+j*W)=1) /\
   V w W (initS+(Sm1+1)*W)=1 /\
   V w W (initS+(Sm1+2)*W)=0:=by
 have hW2:2<=W:=by omega
 have hh:HB w b _:=⟨h⟩
 dsimp only[z37,uS] at hh
 have ⟨hh,h12⟩:=hs hh;have ⟨hh,h11⟩:=hs hh;have ⟨hh,h10⟩:=hs hh
 have ⟨hh,h9⟩:=hs hh;have ⟨hh,h8⟩:=hs hh;have ⟨hh,h7⟩:=hs hh
 have ⟨hh,h6⟩:=hs hh;have ⟨hh,h5⟩:=hs hh;have ⟨hh,h4⟩:=hs hh
 have ⟨hh,h3⟩:=hs hh;have ⟨hh,h2⟩:=hs hh;have ⟨h0',h1⟩:=h0c hh
 simp only[uC_len,u0_len,ubConst1_len,ubConst0Bus_len,ubPow2Bus_len,ubConstBus_len,
   ubBitNot_len,uMB,uS_len,nA,nM,nK,r0,rS] at h0' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
 simp only[uL,r0,rS] at h10 h11 h12
 have hz1:w b=1:=ubConst1_sat hz0 h0'.val
 have hM:V w W (b+1+W)=toNatWord (word.take (n / 2)):=by
   have hmb:=uMB_sat h1.val;simp only[r0,rS] at hmb
   have hpad:readNat w (b+1+W) W=readNat w (b+1+W) (n / 2):=
     q59 (by omega) fun i h1' h2'=>by
       have:=hmb i h2';simp only[r0,rS,List.tail_cons] at this
       rw[this];simp only[show ¬ i<n / 2 by omega,↓reduceIte,hz0]
   rw[V,hpad]
   have htlen:(word.take (n / 2)).length=n / 2:=by simp[hln];omega
   conv_lhs=>rw[← htlen]
   refine readNat_eq_toNatWord w (word.take (n / 2)) (b+1+W) fun i hi=>?_
   have hi':i<n / 2:=by omega
   have:=hmb i (by omega);simp only[r0,rS,List.tail_cons] at this
   rw[this];simp only[hi',↓reduceIte,hin i (by omega)]
   have hget:(word.take (n / 2))[i]! = word[i]'(by omega):=by
     rw[List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
         List.getElem_take]
   rw[hget]
 have hN:V w W (b+1+3*W)=toNatWord (word.drop (n / 2)):=by
   have hmb:=uMB_sat h2.val;simp only[r0,rS] at hmb
   have h3W:b+(1+2*W)+W=b+1+3*W:=by omega
   have hpad:readNat w (b+1+3*W) W=readNat w (b+1+3*W) (n - n / 2):=
     q59 (by omega) fun i h1' h2'=>by
       have:=hmb i h2';simp only[nA,nS,r0,rS,List.tail_cons] at this
       rw[← h3W,this];simp only[show ¬ i<n - n / 2 by omega,↓reduceIte,hz0]
   rw[V,hpad]
   have hdlen:(word.drop (n / 2)).length=n - n / 2:=by simp[hln]
   conv_lhs=>rw[← hdlen]
   refine readNat_eq_toNatWord w (word.drop (n / 2)) (b+1+3*W) fun i hi=>?_
   have hi':i<n - n / 2:=by omega
   have:=hmb i (by omega);simp only[nA,nS,r0,rS,List.tail_cons] at this
   rw[← h3W,this];simp only[hi',↓reduceIte,hin (n / 2+i) (by omega)]
   have hget:(word.drop (n / 2))[i]! = word[n / 2+i]'(by omega):=by
     rw[List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
         List.getElem_drop]
   rw[hget]
 have h0b:=rE (b+1+4*W) (ubConst0Bus_sat hz1 h3.val)
 have h1b:=rE (b+1+5*W) (ubPow2Bus_sat hz0 hz1 h4.val);simp[show 0<W by omega] at h1b
 have h2b:=rE (b+1+6*W) (ubPow2Bus_sat hz0 hz1 h5.val);simp[show 1<W by omega] at h2b
 have hqb:=rE (b+1+7*W) (ubPow2Bus_sat hz0 hz1 h6.val);simp[hLW] at hqb
 have hkb:=rE (b+1+8*W+K*(12*W+2)) (ubConstBus_sat hz1 h7.val) (by ring)
 rw[Nat.mod_eq_of_lt hKW] at hkb
 set p0:=b+1+9*W+K*(12*W+2)
 set initS:=b+hdrL W K Sm1 - (Sm1+3)*W
 have hinitE:b+(1+2*W+2*W+W+W+W+W+(W+K*(12*W+2))+W+Sm1*W+W+W)=initS:=by
   dsimp[initS,hdrL];rw[show 2*(Sm1+3)*W=(Sm1+3)*W+(Sm1+3)*W by ring,
     show (Sm1+3)*W=W+Sm1*W+W+W by ring];omega
 have hp0E:b+(1+2*W+2*W+W+W+W+W+(W+K*(12*W+2)))=p0:=by
   dsimp[p0];omega
 have hbnFin:=ubBitNot_bits h12.val
 have hbnN:=ubBitNot_bits h8.val
 have hbnL:=hL h9;simp only[r0,rS] at hbnL
 have hbnT:=ubBitNot_bits h10.val
 have hbnI:=ubBitNot_bits h11.val
 have hcopy:∀ k (hk:k<Sm1+3) (src:ℕ),
     (∀ i<W,w (p0+k*W+i)=1 - w (src+i))->V w W (initS+k*W)=V w W src:=by
   intro k hk src hinv
   refine readNat_eq_of_bits fun i hi=>?_
   have h1':=hbnFin (k*W+i) (by nlinarith)
   rw[hinitE,show initS+(k*W+i)=initS+k*W+i by omega,
       show p0+(k*W+i)=p0+k*W+i by omega] at h1'
   rw[h1',hinv i hi];generalize w (src+i)=c;fin_cases c <;> decide
 have hs0:V w W initS=toNatWord (word.drop (n / 2)):=by
   have:=hcopy 0 (by omega) (b+1+3*W) fun i hi=>by
     simpa[hp0E] using hbnN i hi
   simpa[hN] using this
 have hsj:∀ j,1<=j->j<Sm1+1->V w W (initS+j*W)=1:=fun j hj1 hj2=>by
   have hstep:=ubBitNot_bits (hbnL (j - 1) (by omega)).val
   have:=hcopy j (by omega) (b+1+5*W) fun i hi=>by
     have h':=hstep i hi
     simp only[r0,rS,List.tail_cons] at h'
     have heq:b+(1+2*W+2*W+W+W+W+W+(W+K*(12*W+2))+W)+(j - 1)*W+i =
         p0+j*W+i:=by
       have hjw:j*W=W+(j - 1)*W:=by
         conv_lhs=>rw[← Nat.sub_add_cancel hj1,Nat.add_comm,Nat.add_mul,one_mul]
       rw[hjw];dsimp[p0];omega
     rwa[heq] at h'
   rw[this,h1b]
 have hst:V w W (initS+(Sm1+1)*W)=1:=by
   have:=hcopy (Sm1+1) (by omega) (b+1+5*W) fun i hi=>by
     have h':=hbnT i hi
     have heq:b+(1+2*W+2*W+W+W+W+W+(W+K*(12*W+2))+W+Sm1*W)+i =
         p0+(Sm1+1)*W+i:=by rw[add_mul,one_mul];dsimp[p0];omega
     rwa[heq] at h'
   rw[this,h1b]
 have hsi:V w W (initS+(Sm1+2)*W)=0:=by
   have:=hcopy (Sm1+2) (by omega) (b+1+4*W) fun i hi=>by
     have h':=hbnI i hi
     have heq:b+(1+2*W+2*W+W+W+W+W+(W+K*(12*W+2))+W+Sm1*W+W)+i =
         p0+(Sm1+2)*W+i:=by rw[add_mul];dsimp[p0];omega
     rwa[heq] at h'
   rw[this,h0b]
 exact⟨hz1,hM,hN,h0b,h1b,h2b,hqb,hkb,hs0,hsj,hst,hsi⟩
def eSqS (w:NE):NE:=2*eMm w+16*w
def z76 (W:ℕ):ℕ:=2*mmL W+16*W
@[simp] lemma vSqS (w v):(eSqS w).val v=z76 (w.val v):=rfl
def z48:UB (fun v=>P2 v/\B 4 3 v/\B 5 3 v/\T 6 v/\B 7 3 v/\B 8 3 v) (R 0):=
 let p1:=v0+eMm v3
 let p2:=p1+eMm v3
 uS (uC (uC (uC (uC (u0 ubModMul (a6 v1 v2 v3 v7 v7 v4))
   ubModMul (a6 v1 v2 v3 v8 v8 v4))
   ubMux (a4 v3 v6 (p1 - v3) v5) (fun _ h=>by simp[p1,mmL] at h ⊢;omega))
   ubMux (a4 v3 v6 (p2 - v3) v5) (fun _ h=>by simp[p2,p1,mmL] at h ⊢;omega))
   pk2 (a3 v3 (p2+5*v3) (p2+11*v3)) (fun _ _=>by simp[p2,p1];omega))
   (eSqS v3) (fun _=>by simp[z76];omega)
@[simp] lemma uSqStep_len (v):z48.len v=z76 (R 3 v):=rfl
lemma z14 {w:ℕ->Fin 2} {b z0 z1 W X zeroBus gt1 mPrev miPrev:ℕ}
   (hz0:w z0=0) (hz1:w z1=1) (hzB:V w W zeroBus=0)
   (h2X:2*V w W X<=2 ^ W)
   (hgt1:w gt1=if 1<V w W X then 1 else 0)
   (hgm:z13 (V w W X) (V w W mPrev) (V w W miPrev))
   (h:HB w b (z48.code [b,z0,z1,W,X,zeroBus,gt1,mPrev,miPrev])) :
   let e:=b+z76 W
   z13 (V w W X) (V w W (e - 2*W)) (V w W (e - W)) /\
   (1<V w W X ->
     V w W (e - 2*W)=(V w W mPrev*V w W mPrev) % V w W X /\
     V w W (e - W)=(V w W miPrev*V w W miPrev) % V w W X):=by
 dsimp only
 dsimp only[z48,uS] at h
 have ⟨h,h4⟩:=hs h;have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h
 simp only[uC_len,u0_len,ubModMul_len,ubMux_len,nA,nS,nM,nK,vMm,r0,rS] at h0' h1 h2 h3 h4
 have hm1:=rE (b+2*mmL W+5*W) (ubMux_sat h2.val) (by omega)
 have hm2:=rE (b+2*mmL W+11*W) (ubMux_sat h3.val) (by omega)
 have p0:=pkA 0 (b+z76 W - 2*W) h4 (e:=by simp[z76];omega)
 have p1:=pkA 1 (b+z76 W - W) h4 (e:=by simp[z76];omega)
 simp at p0 p1
 by_cases hX1:1<V w W X
 . have ⟨hmL,hmiL,hinv⟩:=hgm.1 hX1
   have hsq1:=rE (b+mmL W - W) (ubModMul_sat hz0 hz1 hmL h2X h0'.val) (by dsimp[mmL];omega)
   have hsq2:=rE (b+2*mmL W - W) (ubModMul_sat hz0 hz1 hmiL h2X h1.val) (by dsimp[mmL];omega)
   rw[hgt1] at hm1 hm2;simp only[hX1,↓reduceIte] at hm1 hm2
   rw[p0,show b+mmL W+mmL W+5*W=b+2*mmL W+5*W by omega,hm1,hsq1,
       p1,show b+mmL W+mmL W+11*W=b+2*mmL W+11*W by omega,hm2,
       show b+mmL W+mmL W - W=b+2*mmL W - W by omega,hsq2]
   refine⟨⟨fun _=>⟨Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega),?_⟩,fun hle=>by omega⟩,
           fun _=>⟨rfl,rfl⟩⟩
   calc ((V w W mPrev*V w W mPrev) % V w W X*((V w W miPrev*V w W miPrev) % V w W X)) % V w W X
       = ((V w W mPrev*V w W miPrev) % V w W X*((V w W mPrev*V w W miPrev) % V w W X)) % V w W X:=by
         rw[← Nat.mul_mod,← Nat.mul_mod];congr 1;ring
     _=1:=by rw[hinv,one_mul,Nat.mod_eq_of_lt hX1]
 . rw[hgt1] at hm1 hm2;simp only[hX1,↓reduceIte,hzB] at hm1 hm2
   rw[p0,show b+mmL W+mmL W+5*W=b+2*mmL W+5*W by omega,hm1,
       p1,show b+mmL W+mmL W+11*W=b+2*mmL W+11*W by omega,hm2]
   simp only[show (0:Fin 2)≠1 by decide,↓reduceIte]
   exact⟨⟨fun h'=>absurd h' hX1,fun _=>⟨rfl,rfl⟩⟩,fun h'=>absurd h' hX1⟩
def eTp1 (w:NE):NE:=38*w+9+eDm w+eGcd w
def z81 (W:ℕ):ℕ:=38*W+9+dmL W+gcdL W
@[simp] lemma vTp1 (w v):(eTp1 w).val v=z81 (w.val v):=rfl
def eTp2 (w:NE):NE:=58*w+8
def z78 (W:ℕ):ℕ:=58*W+8
@[simp] lemma vTp2 (w v):(eTp2 w).val v=z78 (w.val v):=rfl
def ePrep (w lm1:NE):NE:=eTp1 w+eTp2 w+lm1*eSqS w+w
def z72 (W Lm1:ℕ):ℕ:=z81 W+z78 W+Lm1*z76 W+W
@[simp] lemma vPrep (w lm1 v):(ePrep w lm1).val v=z72 (w.val v) (lm1.val v):=rfl
abbrev z84 (v:Env):Prop:=
 R 2 v<R 0 v/\R 3 v<R 0 v/\B 6 4 v/\B 7 4 v/\R 8 v+(R 1 v+1)<=R 0 v/\B 9 4 v
def uTP1:UB z84 (R 0):=
 let uA:UB (fun v=>R 2 v<R 0 v/\R 8 v+(R 1 v+1)<=R 0 v) (R 0):=
   uMB v4 (cd v0 (lf v1+1) (lf v8+v0) (lf v2)) (fun _ h=>by simp at h ⊢;split_ifs <;> omega)
 let p1:=v0+2*v4+eDm v4
 let p2:=p1+eGcd v4
 uS (uC (uC (uC (uC (u0 uA (a9 v1 v2 v3 v4 v5 v6 v7 v8 v9) (fun _ h=>by simp[z84] at h ⊢;exact⟨h.1,h.2.2.2.2.1⟩))
   ubDivMod (a4 v3 v4 (v0+v4) v9) (fun _ h=>by simp[z84,uA,uMB] at h ⊢;omega))
   ubGcdAndInv (a5 v2 v3 v4 (p1 - v4) v9) (fun _ h=>by simp[z84,uA,uMB,p1,dmL] at h ⊢;omega))
   ubLt (a4 v3 v4 v7 v9) (fun _ h=>by simp[z84,uA,uMB] at h ⊢;omega))
   ubEq (a4 v3 v4 (p2 - 4*v4) v7) (fun _ h=>by simp[z84,uA,uMB,p2,p1,gcdL] at h ⊢;omega))
   (eTp1 v4) (fun _=>by simp[uA,uMB,z81];omega)
@[simp] lemma uTP1_len (v):uTP1.len v=z81 (R 4 v):=rfl
def uTP2:UB (fun v=>T 1 v/\B 3 2 v/\B 4 2 v/\B 5 2 v/\B 6 2 v/\B 7 2 v/\B 8 2 v/\T 9 v/\T 10 v) (R 0):=
 uS (uC (uC (uC (uC (uC (uC (uC (uC (u0 ubMux (a4 v2 v10 v6 v4))
   ubMux (a4 v2 v9 (v0+5*v2) v3))
   ubMux (a4 v2 v10 v8 v4))
   ubMux (a4 v2 v9 (v0+17*v2) v3))
   ubLt (a4 v1 v2 v4 v7))
   ubLt (a4 v1 v2 v7 v5))
   ubAnd (a2 (v0+36*v2+2) (v0+48*v2+5)))
   ubMux (a4 v2 (v0+48*v2+7) v7 v3))
   pk2 (a3 v2 (v0+11*v2) (v0+23*v2)))
   (eTp2 v2) (fun _=>by simp[z78];omega)
@[simp] lemma uTP2_len (v):uTP2.len v=z78 (R 2 v):=rfl
def q98:UB z84 (R 0):=
 let p1:=v0+2*v4+eDm v4
 let p2:=p1+eGcd v4
 let sqLp:UB (fun v=>P2 v/\2*R 3 v<=R 0 v/\B 4 3 v/\B 5 3 v/\T 6 v) (R 0):=
   uL v7 (eSqS v3) z48
     (a8 (lf v1) (lf v2) (lf v3) (lf v4) (lf v5) (lf v6)
       (lf v0+v0*lf (eSqS v3) - 2*lf v3) (lf v0+v0*lf (eSqS v3) - lf v3))
     (fun _ h=>by simp at h ⊢;omega)
 uS (uC (uC (uC uTP1
   uTP2 (a10 v3 v4 v6 v7 v9 (p1 - v4) (p2 - 4*v4) (p2 - 2*v4) (p2+12*v4+2) (p2+36*v4+8))
     (fun _ h=>by simp[z84,p2,p1,z81,dmL,gcdL] at h ⊢;omega))
   sqLp (a7 v2 v3 v4 v9 v6 (p2+12*v4+2) v5)
     (fun _ h=>by simp[z84,p2,p1,z81,z78] at h ⊢;omega))
   ubPow2Bus (a4 v2 v3 v4 0)
     (fun _ h=>by simp[z84,sqLp,uL] at h ⊢;exact⟨by omega,by omega⟩))
   (ePrep v4 v5) (fun _=>by simp[sqLp,uL,z72])
@[simp] lemma ubTrialPrep_len (v):q98.len v=z72 (R 4 v) (R 5 v):=rfl
lemma q67 {w:ℕ->Fin 2} {b n z0 z1 W Lm1 zeroBus oneBus aRaw X:ℕ}
   (hz0:w z0=0) (hz1:w z1=1) (hnW:n+1<W)
   (hzB:V w W zeroBus=0) (h1B:V w W oneBus=1)
   (h2X:2*V w W X<=2 ^ W)
   (h:SB w b (q98.code [b,n,z0,z1,W,Lm1,zeroBus,oneBus,aRaw,X])) :
   V w W (b+z72 W Lm1 - W)=1 /\
   (∀ j<Lm1+1,z13 (V w W X)
     (V w W (b+z81 W+z78 W+j*z76 W - 2*W))
     (V w W (b+z81 W+z78 W+j*z76 W - W))) /\
   (1<V w W X ->
     V w W (b+W+dmL W)=readNat w aRaw (n+1) % V w W X /\
     V w W (b+z81 W+53*W+8) =
       (if 1<Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X) /\
           Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X)<V w W X
        then Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X) else 0) /\
     (Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X)=1 ->
       ∀ j<Lm1+1,V w W (b+z81 W+z78 W+j*z76 W - 2*W) =
         (readNat w aRaw (n+1) % V w W X) ^ (2 ^ j) % V w W X)):=by
 have hh:HB w b _:=⟨h⟩
 dsimp only[q98,uS] at hh
 have ⟨hh,hPow⟩:=hs hh;have ⟨hh,hSq⟩:=hs hh;have ⟨hT1,hT2⟩:=hs hh
 simp only[uC_len,uTP1_len,uTP2_len,nA,nS,nM,nK,vDm,vGcd,r0,rS] at hT1 hT2 hSq hPow
 simp only[uL,vSqS,r0,rS] at hPow
 dsimp only[uTP1,uS] at hT1
 have ⟨hT1,hEq⟩:=hs hT1;have ⟨hT1,hLt1⟩:=hs hT1;have ⟨hT1,hGcd⟩:=hs hT1;have ⟨hA,hDiv⟩:=h0c hT1
 simp only[uC_len,u0_len,ubDivMod_len,ubGcdAndInv_len,ubLt_len,uMB,uS_len,nA,nS,nM,nK,vDm,vGcd,r0,rS] at hA hDiv hGcd hLt1 hEq
 dsimp only[uTP2,uS] at hT2
 have ⟨hT2,hPk⟩:=hs hT2;have ⟨hT2,hMuxDir⟩:=hs hT2;have ⟨hT2,hAndDir⟩:=hs hT2
 have ⟨hT2,hLtX⟩:=hs hT2;have ⟨hT2,hLtG⟩:=hs hT2;have ⟨hT2,hMi0⟩:=hs hT2
 have ⟨hT2,hMi0a⟩:=hs hT2;have ⟨hM0a,hM0⟩:=h0c hT2
 simp only[uC_len,u0_len,ubMux_len,ubLt_len,ubAnd_len,nA,nM,nK,r0,rS] at hM0a hM0 hMi0a hMi0 hLtG hLtX hAndDir hMuxDir hPk
 have haBus:V w W (b+W)=readNat w aRaw (n+1):=by
   have hmb:=uMB_sat hA.val;simp only[r0,rS] at hmb
   rw[V,q59 (m:=n+1) (by omega) fun i hi1 hi2=>by
     have:=hmb i hi2;simp only[nA,nK,r0,rS,List.tail_cons] at this
     rw[this];simp only[show ¬ i<n+1 by omega,↓reduceIte,hz0]]
   exact readNat_eq_of_bits fun i hi=>by
     have:=hmb i (by omega);simp only[nA,nK,r0,rS,List.tail_cons] at this
     rw[this];simp only[hi,↓reduceIte]
 set p1:=b+2*W+dmL W
 set p2:=p1+gcdL W
 set b2:=b+z81 W
 set sqStart:=b+z81 W+z78 W
 have hgt1:=wE (p2+12*W+2) (ubLt_sat hz1 hLt1.val) (by dsimp[p2,p1];omega)
 rw[h1B] at hgt1
 have hcop:=wE (p2+36*W+8) (ubEq_sat hz1 hEq.val) (by dsimp[p2,p1];omega)
 rw[h1B] at hcop
 have hm0a:=ubMux_sat hM0a.val
 have hm0:=rE (b2+11*W) (ubMux_sat hM0.val) (by dsimp[b2];omega)
 have hmi0a:=rE (b2+17*W) (ubMux_sat hMi0a.val) (by dsimp[b2];omega)
 have hmi0:=rE (b2+23*W) (ubMux_sat hMi0.val) (by dsimp[b2];omega)
 have hg1:=wE (b2+36*W+2) (ubLt_sat hz1 hLtG.val) (by dsimp[b2];omega)
 rw[h1B] at hg1
 have hgX:=wE (b2+48*W+5) (ubLt_sat hz1 hLtX.val) (by dsimp[b2];omega)
 have hdir:=wE (b2+48*W+7) (ubAnd_sat hAndDir.val) (by dsimp[b2];omega)
 have hdirC:=rE (b+z81 W+53*W+8) (ubMux_sat hMuxDir.val) (by dsimp[b2];omega)
 have hpk0:=pkA 0 (sqStart - 2*W) hPk (e:=by simp[sqStart,b2,z78];omega)
 have hpk1:=pkA 1 (sqStart - W) hPk (e:=by simp[sqStart,b2,z78];omega)
 simp at hpk0 hpk1
 have hzAddr:V w W (b+z72 W Lm1 - W)=1:=by
   have:=rE (b+z72 W Lm1 - W) (ubPow2Bus_sat hz0 hz1 hPow.val) (by dsimp[z72];omega)
   simpa[show 0<W by omega] using this
 have haMod_gt1:1<V w W X->V w W (b+W+dmL W)=readNat w aRaw (n+1) % V w W X:=fun hX1=>by
   have:=(ubDivMod_sat hz1 (by omega) h2X hDiv.val).2
   rw[haBus] at this;exact rE (b+W+dmL W) this (by dsimp[dmL];omega)
 have hgcd_gt1:1<V w W X ->
     V w W (p2 - 4*W)=Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X) /\
     V w W (p2 - 2*W)<V w W X /\
     (V w W (p2 - 2*W)*(readNat w aRaw (n+1) % V w W X)) % V w W X =
       Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X) % V w W X:=fun hX1=>by
   have haM:=haMod_gt1 hX1
   have hgi:=ubGcdAndInv_sat hz0 hz1 hX1 h2X hGcd.val
   dsimp only at hgi
   have he1:b+(2*W+dmL W)+gcdL W - 4*W=p2 - 4*W:=by dsimp[p2,p1,gcdL];omega
   have he2:p2 - 4*W+2*W=p2 - 2*W:=by dsimp[p2,p1,gcdL];omega
   rw[he1,he2,show p1 - W=b+W+dmL W by dsimp[p1,dmL];omega,haM] at hgi
   exact hgi
 have hgm0:z13 (V w W X) (V w W (sqStart - 2*W)) (V w W (sqStart - W)):=by
   rw[hpk0,hpk1,show b+z81 W+11*W=b2+11*W by rfl,
       show b+z81 W+23*W=b2+23*W by rfl,hm0,hmi0,hgt1]
   constructor
   . intro hX1
     have haM:=haMod_gt1 hX1
     have ⟨hgE,hinvL,hinvM⟩:=hgcd_gt1 hX1
     simp only[hX1,↓reduceIte,hm0a,hmi0a,hcop,hgE,h1B]
     by_cases hc:Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X)=1
     . simp only[hc,↓reduceIte,show p1 - W=b+W+dmL W by dsimp[p1,dmL];omega,haM]
       rw[hc,Nat.mod_eq_of_lt hX1] at hinvM
       exact⟨Nat.mod_lt _ (by omega),hinvL,by rwa[mul_comm]⟩
     . simp only[hc,↓reduceIte]
       exact⟨hX1,hX1,by simp[Nat.mod_eq_of_lt hX1]⟩
   . intro hXle
     have hnot:¬ 1<V w W X:=by omega
     simp only[hnot,↓reduceIte,hzB];exact⟨rfl,rfl⟩
 have hlp:=hL hSq
 simp only[nA,nS,nM,nK,vSqS,r0,rS] at hlp
 have hsqInv:∀ j ≤ Lm1,
     z13 (V w W X) (V w W (sqStart+j*z76 W - 2*W))
       (V w W (sqStart+j*z76 W - W)) /\
     (1<V w W X->Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X)=1 ->
       V w W (sqStart+j*z76 W - 2*W)=(readNat w aRaw (n+1) % V w W X) ^ (2 ^ j) % V w W X):=by
   intro j hj
   induction j with
   | zero=>
     simp only[zero_mul,add_zero,pow_zero,pow_one]
     refine⟨hgm0,fun hX1 hc=>?_⟩
     have haM:=haMod_gt1 hX1;have ⟨hgE,_,_⟩:=hgcd_gt1 hX1
     rw[hpk0,show b+z81 W+11*W=b2+11*W by rfl,hm0,hgt1]
     simp only[hX1,↓reduceIte,hm0a,hcop,hgE,hc,↓reduceIte]
     rw[show p1 - W=b+W+dmL W by dsimp[p1,dmL];omega,haM,
         Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
   | succ j ih=>
     have ⟨hgp,hpw⟩:=ih (by omega)
     have hstep:=hlp j (by omega)
     simp only[r0,rS,List.tail_cons] at hstep
     have hbaseE:b+(z81 W+z78 W)=sqStart:=by dsimp[sqStart];omega
     rw[hbaseE] at hstep
     have hres:=z14 hz0 hz1 hzB h2X hgt1 hgp hstep
     have he1:sqStart+j*z76 W+z76 W=sqStart+(j+1)*z76 W:=by ring
     rw[he1] at hres
     refine⟨hres.1,fun hX1 hc=>?_⟩
     rw[(hres.2 hX1).1,hpw hX1 hc,← Nat.mul_mod,← pow_add,← two_mul,← pow_succ']
 refine⟨hzAddr,fun j hj=>(hsqInv j (by omega)).1,fun hX1=>?_⟩
 have ⟨hgE,_,_⟩:=hgcd_gt1 hX1
 refine⟨haMod_gt1 hX1,?_,fun hc j hj=>(hsqInv j (by omega)).2 hX1 hc⟩
 rw[hdirC,hdir,hg1,hgX,hgE,hzB]
 by_cases h1:1<Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X) <;>
   by_cases h2:Nat.gcd (readNat w aRaw (n+1) % V w W X) (V w W X)<V w W X <;>
   simp[h1,h2]
def z32:QBlock:=
 let q:=lf (lf v10)+v1*lf (lf v5)+v0
 let mj:=lf (lf v6)+v1*eSqS (lf (lf v3)) - 2*lf (lf v3)
 let mij:=lf (lf v6)+v1*eSqS (lf (lf v3)) - lf (lf v3)
 let arg:=a10 (lf (lf v0)) (lf (lf v1)) (lf (lf v2)) (lf (lf v3)) q mj mij
   (lf (lf v7)) (lf (lf v8)) (lf (lf v9))
 qSeq (qSeq (qH q.val q.ok) (z29.comp arg.fn arg.ok)) (qH q.val q.ok)
def z25:QBlock:=
 let q:=lf (lf v11)+v1*lf (lf v5)+v0
 let mj:=lf (lf v6)+v1*eSqS (lf (lf v3)) - 2*lf (lf v3)
 let mij:=lf (lf v6)+v1*eSqS (lf (lf v3)) - lf (lf v3)
 let arg:=a10 (lf (lf v0)) (lf (lf v1)) (lf (lf v2)) (lf (lf v3)) q mj mij
   (lf (lf v7)) (lf (lf v8)) (lf (lf v9))
 qSeq (qSeq (qSeq (qH q.val q.ok) (z29.comp arg.fn arg.ok)) (qT6 q.val q.ok)) (qH q.val q.ok)
lemma q92 (v:Env):z32.len v=benL (R 3 v.tail.tail)+2:=by
 dsimp only[z32,qSeq,qH,QBlock.comp]
 rw[q88];simp only[r0,rS];omega
lemma q86 (v:Env):z25.len v=benL (R 3 v.tail.tail)+8:=by
 dsimp only[z25,qSeq,qH,qT6,QBlock.comp]
 rw[q88];simp only[r0,rS];omega
def z50 (W L K:ℕ):ℕ:=L*(K*(benL W+2))+L*(K*(benL W+8))
def eKitGad (w l k:NE):NE:=l*(k*(eBen w+2))+l*(k*(eBen w+8))
@[simp] lemma vKitGad (w l k v):(eKitGad w l k).val v=z50 (w.val v) (l.val v) (k.val v):=rfl
def z40:QBlock:=
 let cIn:=qIter (lf v5).val (eBen (lf v3)+2).val (lf v5).ok (eBen (lf v3)+2).ok z32
   (fun v _ _=>by rw[q92];rfl)
 let sIn:=qIter (lf v5).val (eBen (lf v3)+8).val (lf v5).ok (eBen (lf v3)+8).ok z25
   (fun v _ _=>by rw[q86];rfl)
 let cOut:=qIter v4.val (v5*(eBen v3+2)).val v4.ok (v5*(eBen v3+2)).ok cIn
   (fun _ _ _=>rfl)
 let sOut:=qIter v4.val (v5*(eBen v3+8)).val v4.ok (v5*(eBen v3+8)).ok sIn
   (fun _ _ _=>rfl)
 qSeq cOut sOut
@[simp] lemma qKitaev_len (v:Env):z40.len v=z50 (R 3 v) (R 4 v) (R 5 v):=rfl
lemma q3 {α:Type*} (A B:ℕ) (f:ℕ->ℕ->List α) :
   (List.range A).flatMap (fun j=>(List.range B).flatMap (fun k=>f j k)) =
     (List.ofFn fun idx:Fin (A*B)=>f (idx.val / B) (idx.val % B)).flatten:=by
 induction A with
 | zero=>simp
 | succ A ih=>
   rw[List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,ih]
   have hmul:(A+1)*B=A*B+B:=by ring
   have hof:(List.ofFn fun idx:Fin ((A+1)*B)=>f (idx.val / B) (idx.val % B)) =
       (List.ofFn fun idx:Fin (A*B)=>f (idx.val / B) (idx.val % B)) ++
       (List.ofFn fun k:Fin B=>f A k.val):=by
     refine List.ext_getElem (by simp[hmul]) fun i h1 h2=>?_
     rw[List.getElem_ofFn]
     by_cases hi:i<A*B
     . rw[List.getElem_append_left (by simp;exact hi),List.getElem_ofFn]
     . rw[List.getElem_append_right (by simp;omega),List.getElem_ofFn]
       have hB:0<B:=by
         by_contra h0
         have hB0:B=0:=by omega
         subst hB0;simp at h1
       have hlt:i<(A+1)*B:=by simpa using h1
       have hq:i / B=A:=by
         have:i=B*A+(i - A*B):=by rw[mul_comm];omega
         rw[this,Nat.mul_add_div hB,Nat.div_eq_of_lt (by nlinarith:i - A*B<B),add_zero]
       have hr:i % B=i - A*B:=by
         have:i=A*B+(i - A*B):=by omega
         conv_lhs=>rw[this]
         rw[Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by nlinarith:i - A*B<B)]
       simp[hq,hr]
   rw[hof,List.flatten_append]
   congr 1
   have hrg:List.ofFn (fun k:Fin B=>f A k.val)=(List.range B).map (fun k=>f A k):=
     List.ext_getElem (by simp) fun i _ _=>by simp
   rw[hrg]
   have hfm:∀(l:List ℕ) (g:ℕ->List α),(l.map g).flatten=l.flatMap g:=fun l g=>by
     induction l with | nil=>rfl | cons x xs ih=>simp[ih]
   exact (hfm _ _).symm
lemma q21 {α:Type*} (L K:ℕ) (f1 f2:ℕ->ℕ->List α) :
   (List.range L).flatMap (fun j=>(List.range K).flatMap (fun k=>f1 j k)) ++
   (List.range L).flatMap (fun j=>(List.range K).flatMap (fun k=>f2 j k)) =
     (List.ofFn fun idx:Fin (2*L*K)=>
       if idx.val<L*K then f1 (idx.val / K) (idx.val % K)
       else f2 ((idx.val - L*K) / K) ((idx.val - L*K) % K)).flatten:=by
 rw[q3,q3,← List.flatten_append]
 congr 1
 refine List.ext_getElem (by simp;ring) fun i h1 h2=>?_
 rw[List.getElem_ofFn]
 by_cases hi:i<L*K
 . rw[List.getElem_append_left (by simp;exact hi),List.getElem_ofFn,ite_eq_left hi]
 . rw[List.getElem_append_right (by simp;omega),List.getElem_ofFn,ite_eq_right hi]
   simp
lemma q82 {w sB z0 z1 W L K sqStart zB z' X pCos pSin:ℕ}
   (hsB:sB+z77 W<=w) (hz0:z0<sB) (hz1:z1<sB)
   (hsqLo:2*W<=sqStart) (hsqHi:sqStart+(L - 1)*z76 W<=sB)
   (hzB:zB+W<=sB) (hz':z'+W<=sB) (hX:X+W<=sB)
   (hCos:pCos+L*K<=sB) (hSin:pSin+L*K<=sB) :
   QValid w (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]):=by
 have hbm:∀(j:ℕ),j<L->∀(q:ℕ),q<sB ->
     QValid w (z29.gates [sB,z0,z1,W,q,sqStart+j*z76 W - 2*W,
       sqStart+j*z76 W - W,zB,z',X]):=fun j hj q hq=>by
   have hjl:j*z76 W<=(L - 1)*z76 W:=Nat.mul_le_mul_right _ (by omega)
   exact q77 hsB hz0 hz1 hq (by omega) (by omega) hzB hz' hX
 intro g hg
 simp only[z40,qSeq,qIter,z32,z25,qH,qT6,QBlock.comp,
   List.mem_append,List.mem_flatMap,List.mem_range,nA,nS,nM,nK,vSqS,r0,rS,
   List.tail_cons] at hg
 rcases hg with ⟨j,hj,k,hk,hg⟩ | ⟨j,hj,k,hk,hg⟩
 . have hq:pCos+j*K+k<sB:=by
     have:j*K+k<L*K:=by
       have:=Nat.mul_le_mul_right K (show j+1<=L by omega)
       rw[add_mul,one_mul] at this;omega
     omega
   rcases hg with (hg | hg) | hg
   . rw[List.mem_singleton] at hg;subst hg;exact by dsimp[RawQGate.Valid];omega
   . exact hbm j hj _ hq g hg
   . rw[List.mem_singleton] at hg;subst hg;exact by dsimp[RawQGate.Valid];omega
 . have hq:pSin+j*K+k<sB:=by
     have:j*K+k<L*K:=by
       have:=Nat.mul_le_mul_right K (show j+1<=L by omega)
       rw[add_mul,one_mul] at this;omega
     omega
   rcases hg with ((hg | hg) | hg) | hg
   . rw[List.mem_singleton] at hg;subst hg;exact by dsimp[RawQGate.Valid];omega
   . exact hbm j hj _ hq g hg
   . rw[List.mem_replicate] at hg;rw[hg.2];exact by dsimp[RawQGate.Valid];omega
   . rw[List.mem_singleton] at hg;subst hg;exact by dsimp[RawQGate.Valid];omega
lemma q54 {sB z0 z1 W L K sqStart zB z' X pCos pSin:ℕ} {Act:ℕ->Prop}
   (hZ:∀ k,zB<=k->k<zB+W->Act k)
   (hCos:∀ k,pCos<=k->k<pCos+L*K->Act k)
   (hSin:∀ k,pSin<=k->k<pSin+L*K->Act k)
   (hZ':∀ k,z'<=k->k<z'+W->Act k)
   (hS:∀ k,sB<=k->k<sB+z77 W->Act k) :
   ∀ g ∈ z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin],g.WritesTo Act:=by
 intro g hg
 simp only[z40,qSeq,qIter,z32,z25,qH,qT6,QBlock.comp,
   List.mem_append,List.mem_flatMap,List.mem_range,nA,nS,nM,nK,vSqS,r0,rS,
   List.tail_cons] at hg
 rcases hg with ⟨j,hj,k,hk,hg⟩ | ⟨j,hj,k,hk,hg⟩
 . have hq:j*K+k<L*K:=by
     have:=Nat.mul_le_mul_right K (show j+1<=L by omega);rw[add_mul,one_mul] at this;omega
   rcases hg with (hg | hg) | hg
   . rw[List.mem_singleton] at hg;subst hg;exact hCos _ (by omega) (by omega)
   . exact q45 hZ hZ' hS g hg
   . rw[List.mem_singleton] at hg;subst hg;exact hCos _ (by omega) (by omega)
 . have hq:j*K+k<L*K:=by
     have:=Nat.mul_le_mul_right K (show j+1<=L by omega);rw[add_mul,one_mul] at this;omega
   rcases hg with ((hg | hg) | hg) | hg
   . rw[List.mem_singleton] at hg;subst hg;exact hSin _ (by omega) (by omega)
   . exact q45 hZ hZ' hS g hg
   . rw[List.mem_replicate] at hg;rw[hg.2];exact hSin _ (by omega) (by omega)
   . rw[List.mem_singleton] at hg;subst hg;exact hSin _ (by omega) (by omega)
lemma q49 {w sB z0 z1 W L K sqStart zB z' X pCos pSin:ℕ}
   (hsB:sB+z77 W<=w) (hz'sB:z'+W<=sB)
   (hz0:z0<zB) (hz1:z1<zB) (hX:X+W<=zB)
   (_hsqLo:2*W<=sqStart) (hsqHi:sqStart+(L - 1)*z76 W<=zB)
   (hzB:zB+W<=pCos) (hCS:pCos+L*K<=pSin) (hSin:pSin+L*K<=z')
   (hv:QValid w (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]))
   (x0:Bits w) (hx0:x0 ⟨z0,by omega⟩=0) (hx1:x0 ⟨z1,by omega⟩=1)
   (h2X:2*readBus x0 X W<=2 ^ W)
   (hgm:∀ j<L,z13 (readBus x0 X W)
     (readBus x0 (sqStart+j*z76 W - 2*W) W) (readBus x0 (sqStart+j*z76 W - W) W))
   (hws0:∀ q:Fin w,z'<=q.val->x0 q=0) :
   ∀ y:Bits w,runQ (toQGateList (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) hv) (ket x0) y≠0 ->
     (∀ q:Fin w,q.val<zB->y q=x0 q)/\(∀ q:Fin w,z'<=q.val->y q=0):=by
 let Inv (ψ:Amp w):Prop:=∀ y:Bits w,ψ y≠0 ->
   (∀ q:Fin w,q.val<zB->y q=x0 q)/\(∀ q:Fin w,z'<=q.val->y q=0)
 have hInv_init:Inv (ket x0):=fun y hy=>by
   have heq:y=x0:=by by_contra hne;simp[ket,hne] at hy
   subst heq;exact⟨fun _ _=>rfl,hws0⟩
 have hInv_H:∀(q:ℕ) (hq1:zB+W<=q) (hq2:q<z') (hvq:QValid w [.H q]) (ψ:Amp w),
     Inv ψ->Inv (runQ (toQGateList [.H q] hvq) ψ):=by
   intro q hq1 hq2 hvq ψ hψ y hy
   obtain⟨x,hx,hxy⟩:=runQ_support _ ψ y hy
   have hpre:=runQ_preserves_ctrl (fun p:Fin w=>p.val≠q) _ (by
     intro g hg;simp[toQGateList,RawQGate.toQGate] at hg;subst hg;simp[PreservesCtrl]) x y hxy
   have ⟨h1,h2⟩:=hψ x hx
   exact⟨fun p hp=>(hpre p (by omega)).symm.trans (h1 p hp),
          fun p hp=>(hpre p (by omega)).symm.trans (h2 p hp)⟩
 have hInv_T6:∀(q:ℕ) (hq1:zB+W<=q) (hq2:q<z') (hvq:QValid w (List.replicate 6 (.T q))) (ψ:Amp w),
     Inv ψ->Inv (runQ (toQGateList (List.replicate 6 (.T q)) hvq) ψ):=by
   intro q hq1 hq2 hvq ψ hψ y hy
   obtain⟨x,hx,hxy⟩:=runQ_support _ ψ y hy
   have hpre:=runQ_preserves_ctrl (fun p:Fin w=>p.val≠q) _ (by
     intro g hg
     have hact:=q50 (fun k=>k=q) (List.replicate 6 (.T q)) hvq
       (fun rg hrg=>by rw[List.mem_replicate] at hrg;rw[hrg.2];rfl) g hg
     exact hact) x y hxy
   have ⟨h1,h2⟩:=hψ x hx
   exact⟨fun p hp=>(hpre p (by omega)).symm.trans (h1 p hp),
          fun p hp=>(hpre p (by omega)).symm.trans (h2 p hp)⟩
 have hInv_ben:∀(j:ℕ) (hj:j<L) (q:ℕ) (hq1:zB+W<=q) (hq2:q<z')
     (hvb:QValid w (z29.gates [sB,z0,z1,W,q,sqStart+j*z76 W - 2*W,
       sqStart+j*z76 W - W,zB,z',X])) (ψ:Amp w),
     Inv ψ->Inv (runQ (toQGateList (z29.gates [sB,z0,z1,W,q,sqStart+j*z76 W - 2*W,
       sqStart+j*z76 W - W,zB,z',X]) hvb) ψ):=by
   intro j hj q hq1 hq2 hvb ψ hψ y hy
   obtain⟨x,hx,hxy⟩:=runQ_support _ ψ y hy
   have ⟨h1,h2⟩:=hψ x hx
   have hjl:j*z76 W<=(L - 1)*z76 W:=Nat.mul_le_mul_right _ (by omega)
   have hB:∀ a,a+W<=zB->readBus x a W=readBus x0 a W:=fun a ha=>
     readNat_congr fun i hi=>by
       rw[liftBits_lt x (by omega),liftBits_lt x0 (by omega)];exact h1 ⟨a+i,by omega⟩ (by dsimp;omega)
   have hbk:=q95 hsB hz'sB (by omega) (by omega) hq2 (by omega) (by omega) (by omega)
     (by omega) (Or.inr hq1) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hX)
     (Or.inl hz0) (Or.inl hz1) hvb x
     (by rw[h1 ⟨z0,by omega⟩ hz0];exact hx0)
     (by rw[h1 ⟨z1,by omega⟩ hz1];exact hx1)
     (fun p hp1 _=>h2 p hp1) (fun p hp1 _=>h2 p (by omega))
     (by rw[hB X hX];exact h2X)
     (by rw[hB X hX,hB (sqStart+j*z76 W - 2*W) (by omega),
             hB (sqStart+j*z76 W - W) (by omega)];exact hgm j hj)
   rw[hbk] at hxy
   set nval:=if x ⟨q,by omega⟩=1/\readBus x zB W<readBus x X W then
     (readBus x (sqStart+j*z76 W - 2*W) W*readBus x zB W) % readBus x X W
     else readBus x zB W
   have heq:y=writeNat zB W nval x:=by by_contra hne;simp[ket,hne] at hxy
   subst heq
   exact⟨fun p hp=>by rw[z62 x p (Or.inl hp)];exact h1 p hp,
          fun p hp=>by rw[z62 x p (Or.inr (by omega))];exact h2 p hp⟩
 have hInv_list:∀(gs:List (List RawQGate)) (hvg:QValid w gs.flatten),
     (∀ l ∈ gs,∀(hvl:QValid w l) (ψ:Amp w),Inv ψ->Inv (runQ (toQGateList l hvl) ψ)) ->
     ∀ ψ,Inv ψ->Inv (runQ (toQGateList gs.flatten hvg) ψ):=by
   intro gs
   induction gs with
   | nil=>intro _ _ ψ hψ;exact hψ
   | cons l ls ih=>
     intro hvg hall ψ hψ
     have hvl:QValid w l:=fun g hg=>hvg g (List.mem_append_left _ hg)
     have hvls:QValid w ls.flatten:=fun g hg=>hvg g (List.mem_append_right _ hg)
     rw[z67 List.flatten_cons hvg (by simpa using hvg),z22,runQ_append]
     exact ih hvls (fun l' hl'=>hall l' (List.mem_cons_of_mem _ hl')) _
       (hall l List.mem_cons_self hvl ψ hψ)
 let Graw:Fin (2*L*K)->List RawQGate:=fun idx=>
   if idx.val<L*K then
     let j:=idx.val / K;let k:=idx.val % K;let q:=pCos+j*K+k
     ([.H q] ++ z29.gates [sB,z0,z1,W,q,sqStart+j*z76 W - 2*W,
       sqStart+j*z76 W - W,zB,z',X]) ++ [.H q]
   else
     let j:=(idx.val - L*K) / K;let k:=(idx.val - L*K) % K;let q:=pSin+j*K+k
     ((([.H q] ++ z29.gates [sB,z0,z1,W,q,sqStart+j*z76 W - 2*W,
       sqStart+j*z76 W - W,zB,z',X]) ++ List.replicate 6 (.T q)) ++ [.H q])
 have heqG:z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin] =
     (List.ofFn Graw).flatten:=by
   dsimp only[z40,qSeq,qIter,z32,z25,qH,qT6,QBlock.comp,Graw]
   simp only[nA,nS,nM,nK,vSqS,r0,rS,List.tail_cons]
   exact q21 L K _ _
 have hvg:QValid w (List.ofFn Graw).flatten:=heqG ▸ hv
 rw[z67 heqG hv hvg]
 refine hInv_list (List.ofFn Graw) hvg (fun l hl hvl ψ hψ=>?_) (ket x0) hInv_init
 obtain⟨idx,rfl⟩:=List.mem_ofFn.mp hl
 dsimp only[Graw] at hvl ⊢
 by_cases hi:idx.val<L*K
 . simp only[hi,↓reduceIte] at hvl ⊢
   have hKpos:0<K:=by
     by_contra h0
     have hK0:K=0:=by omega
     subst hK0;simp at hi
   have hj:idx.val / K<L:=(Nat.div_lt_iff_lt_mul hKpos).mpr hi
   have hk:idx.val % K<K:=Nat.mod_lt _ hKpos
   have hqlt:idx.val / K*K+idx.val % K<L*K:=by rw[Nat.div_add_mod' idx.val K];exact hi
   rw[z22,z22,runQ_append,runQ_append]
   exact hInv_H _ (by omega) (by omega) _ _
     (hInv_ben _ hj _ (by omega) (by omega) _ _ (hInv_H _ (by omega) (by omega) _ ψ hψ))
 . simp only[hi,↓reduceIte] at hvl ⊢
   have hlt2:idx.val<L*K+L*K:=by
     have:2*L*K=L*K+L*K:=by ring
     have:=idx.isLt;omega
   have hsub:idx.val - L*K<L*K:=by omega
   have hKpos:0<K:=by
     by_contra h0
     have hK0:K=0:=by omega
     subst hK0;simp at hsub
   have hj:(idx.val - L*K) / K<L:=(Nat.div_lt_iff_lt_mul hKpos).mpr hsub
   have hqlt:(idx.val - L*K) / K*K+(idx.val - L*K) % K<L*K:=by
     rw[Nat.div_add_mod' (idx.val - L*K) K];exact hsub
   rw[z22,z22,z22,runQ_append,runQ_append,runQ_append]
   exact hInv_H _ (by omega) (by omega) _ _
     (hInv_T6 _ (by omega) (by omega) _ _
       (hInv_ben _ hj _ (by omega) (by omega) _ _ (hInv_H _ (by omega) (by omega) _ ψ hψ)))
def z20 (W L a Xv dec:ℕ):Prop:=
 let g:=Phase2.cfExtractFn (2*W) dec (2 ^ (L+1)) a Xv
 1<g/\g<Xv/\g ∣ Xv
instance instDecFactorHit (W L a Xv dec:ℕ):Decidable (z20 W L a Xv dec):=
 inferInstanceAs (Decidable (1<Phase2.cfExtractFn (2*W) dec (2 ^ (L+1)) a Xv /\
   Phase2.cfExtractFn (2*W) dec (2 ^ (L+1)) a Xv<Xv /\
   Phase2.cfExtractFn (2*W) dec (2 ^ (L+1)) a Xv ∣ Xv))
def z43 (L K pCos pSin:ℕ) {w:ℕ} (y:Bits w):ℕ:=
 Phase2.kitaevDecode L
   (fun j=>∑ k:Fin K,if liftBits y (pCos+j.val*K+k.val)=0 then 1 else 0)
   (fun j=>∑ k:Fin K,if liftBits y (pSin+j.val*K+k.val)=0 then 1 else 0) K
lemma q1 {n W L K X a r:ℕ}
   (hW:W=pW n) (hL:L=pL n) (hK:K=pK n)
   (hXlt:X<2 ^ n) (hX3:3<=X) (hcop:Nat.gcd a X=1)
   (hr1:1<=r) (hrX:r<X) (hrev:r % 2=0) (hpow:a ^ r % X=1)
   (hne1:a ^ (r / 2) % X≠1) (hnen1:a ^ (r / 2) % X≠X - 1) :
   (7:ℝ) / (8*((n:ℝ)+1)) <=
     (1 / (r:ℝ))*∑ s:Fin r,∑ vs:Fin (2*L)->Bits K,
       if (let g:=Phase2.cfExtractFn (2*W) (Phase2.kitaevDec L K vs) (2 ^ (L+1)) a X;1<g/\g<X/\g ∣ X)
       then Phase2.jointBernWeight (Phase2.kitaevPs r L s.val) vs else 0:=by
 subst hW hL hK
 exact Phase2.kitaev_good_eigen_prob hXlt hX3 hcop hr1 hrX hrev hpow hne1 hnen1
set_option maxHeartbeats 400000 in
lemma q16 {w n W L K sB z0 z1 sqStart zB z' X pCos pSin:ℕ}
   (hW:W=pW n) (hL:L=pL n) (hK:K=pK n)
   (hsB:sB+z77 W<=w) (hz'sB:z'+W<=sB)
   (hz0:z0<zB) (hz1:z1<zB) (hX:X+W<=zB)
   (hsqLo:2*W<=sqStart) (hsqHi:sqStart+(L - 1)*z76 W<=zB)
   (hzB:zB+W<=pCos) (hCS:pCos+L*K<=pSin) (hSin:pSin+L*K<=z')
   (hv:QValid w (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]))
   (x0:Bits w) (hx0:x0 ⟨z0,by omega⟩=0) (hx1:x0 ⟨z1,by omega⟩=1)
   (hz1B:readBus x0 zB W=1)
   (hclean:∀ q:Fin w,zB+W<=q.val->x0 q=0)
   (a:ℕ) (hXlt:readBus x0 X W<2 ^ n) (hX3:3<=readBus x0 X W)
   (hgood:Phase2.HasGoodOrder (readBus x0 X W) a)
   (hgm:∀ j<L,z13 (readBus x0 X W)
     (readBus x0 (sqStart+j*z76 W - 2*W) W)
     (readBus x0 (sqStart+j*z76 W - W) W))
   (hmpow:∀ j<L,
     readBus x0 (sqStart+j*z76 W - 2*W) W=a ^ (2 ^ j) % readBus x0 X W) :
   (7:ℝ) / (8*((n:ℝ)+1)) <=
     probEvent (fun y=>z20 W L a (readBus x0 X W) (z43 L K pCos pSin y))
       (runQ (toQGateList (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) hv) (ket x0)):=by
 let Xv:=readBus x0 X W
 have hKpos:0<K:=by rw[hK];dsimp[pK,pL];omega
 have h2X:2*Xv<=2 ^ W:=by
   have:2 ^ (n+1)<=2 ^ W:=Nat.pow_le_pow_right (by decide) (by rw[hW];dsimp[pW];omega)
   rw[pow_succ'] at this;omega
 obtain⟨hcop,r,hrX',hr1,hrev,hpow,hmin,hne1,hnen1⟩:=hgood
 have hrX:r<Xv:=Finset.mem_range.mp hrX'
 have hr0:0<r:=by omega
 let m:=2*L*K
 have hmE:m=L*K+L*K:=by dsimp[m];ring
 let qs:Fin m->Fin w:=fun idx=>
   if h:idx.val<L*K then ⟨pCos+idx.val,by omega⟩
   else ⟨pSin+(idx.val - L*K),by have:=idx.isLt;omega⟩
 have hinj_q:Function.Injective qs:=fun i1 i2 heq=>by
   have hv':=congrArg Fin.val heq
   dsimp only[qs] at hv'
   split_ifs at hv' with h1 h2 <;> (dsimp at hv';exact Fin.ext (by omega))
 let enc:Fin r->Bits w:=fun t=>writeNat zB W (a ^ t.val % Xv) x0
 have henc0:enc ⟨0,hr0⟩=x0:=by
   dsimp only[enc];rw[pow_zero,Nat.mod_eq_of_lt (by omega:1<Xv),← hz1B,writeNat_readBus]
 have hinj_e:Function.Injective enc:=fun t1 t2 heq=>by
   have hrb:=congrArg (fun y=>readBus y zB W) heq
   dsimp only[enc] at hrb
   rw[readBus_writeNat (by omega),readBus_writeNat (by omega),
       Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)),
       Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))] at hrb
   by_contra hne
   have hlt:∀ u v:Fin r,u.val<v.val->a ^ u.val % Xv=a ^ v.val % Xv->False:=fun u v huv hm=>by
     have hpos:1<=a ^ (v.val - u.val):=by
       cases a with
       | zero=>rw[Nat.gcd_zero_left] at hcop;omega
       | succ a'=>exact Nat.pow_pos (Nat.succ_pos a')
     have h1:a ^ v.val=a ^ u.val*a ^ (v.val - u.val):=by rw[← pow_add,Nat.add_sub_cancel' (le_of_lt huv)]
     have heq1:a ^ u.val*(a ^ (v.val - u.val) - 1)+a ^ u.val=a ^ v.val:=by
       rw[mul_tsub,mul_one,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hpos),← h1]
     have hmodeq:a ^ u.val*(a ^ (v.val - u.val) - 1)+a ^ u.val ≡ 0+a ^ u.val [MOD Xv]:=by
       change (a ^ u.val*(a ^ (v.val - u.val) - 1)+a ^ u.val) % Xv=(0+a ^ u.val) % Xv
       rw[heq1,zero_add];exact hm.symm
     have hd:Xv ∣ a ^ u.val*(a ^ (v.val - u.val) - 1):=
       Nat.dvd_of_mod_eq_zero (by simpa[Nat.ModEq] using Nat.ModEq.add_right_cancel' (a ^ u.val) hmodeq)
     have hd2:Xv ∣ a ^ (v.val - u.val) - 1:=
       ((Nat.Coprime.pow_left u.val hcop).symm).dvd_of_dvd_mul_left hd
     have hm1:a ^ (v.val - u.val) % Xv=1:=by
       obtain⟨c,hc⟩:=hd2
       rw[show a ^ (v.val - u.val)=Xv*c+1 by omega,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
     exact hmin (v.val - u.val) (Finset.mem_range.mpr (by omega)) (by omega) hm1
   rcases lt_or_gt_of_ne (fun e=>hne (Fin.ext e)) with h1 | h2
   . exact hlt t1 t2 h1 hrb
   . exact hlt t2 t1 h2 hrb.symm
 have hzero:∀ t i,enc t (qs i)=0:=fun t i=>by
   have hge:zB+W<=(qs i).val:=by dsimp[qs];split_ifs <;> (dsimp;omega)
   dsimp only[enc];rw[z62 x0 (qs i) (Or.inr hge)];exact hclean (qs i) hge
 let jOf:Fin m->ℕ:=fun idx=>
   if idx.val<L*K then idx.val / K else (idx.val - L*K) / K
 let step:Fin m->ℕ:=fun idx=>2 ^ jOf idx
 let isSin:Fin m->Bool:=fun idx=>decide (L*K<=idx.val)
 let Uraw:Fin m->List RawQGate:=fun idx=>
   z29.gates [sB,z0,z1,W,(qs idx).val,sqStart+jOf idx*z76 W - 2*W,
     sqStart+jOf idx*z76 W - W,zB,z',X]
 have hUv:∀ idx:Fin m,QValid w (Uraw idx):=fun idx=>by
   dsimp only[Uraw]
   have hj:jOf idx<L:=by
     dsimp only[jOf];split_ifs with h1
     . exact (Nat.div_lt_iff_lt_mul hKpos).mpr h1
     . exact (Nat.div_lt_iff_lt_mul hKpos).mpr (by have:=idx.isLt;omega)
   have hq:(qs idx).val<z':=by dsimp[qs];split_ifs <;> (dsimp;have:=idx.isLt;omega)
   have hjl:=Nat.mul_le_mul_right (z76 W) (show jOf idx<=L - 1 by omega)
   exact q77 hsB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hz'sB (by omega)
 let U:Fin m->List (QGate w):=fun idx=>toQGateList (Uraw idx) (hUv idx)
 have hUact:∀(idx:Fin m) (v:Bits m) (t:Fin r),
     runQ (U idx) (ket (Phase2.setBits qs v (enc t))) =
       if v idx=0 then ket (Phase2.setBits qs v (enc t))
       else ket (Phase2.setBits qs v (enc ⟨(t.val+step idx) % r,Nat.mod_lt _ hr0⟩)):=by
   intro idx v t
   set x:=Phase2.setBits qs v (enc t)
   have hj:jOf idx<L:=by
     dsimp only[jOf];split_ifs with h1
     . exact (Nat.div_lt_iff_lt_mul hKpos).mpr h1
     . exact (Nat.div_lt_iff_lt_mul hKpos).mpr (by have:=idx.isLt;omega)
   have hq_ge:zB+W<=(qs idx).val:=by dsimp[qs];split_ifs <;> (dsimp;omega)
   have hq_lt:(qs idx).val<z':=by dsimp[qs];split_ifs <;> (dsimp;have:=idx.isLt;omega)
   have hjl:jOf idx*z76 W<=(L - 1)*z76 W:=Nat.mul_le_mul_right _ (by omega)
   have hnoQ:∀ q:Fin w,q.val<pCos\/z'<=q.val->∀ i,q≠qs i:=fun q hq i he=>by
     subst he;dsimp[qs] at hq;split_ifs at hq <;> (dsimp at hq;have:=i.isLt;omega)
   have hx_lt:∀ q:Fin w,q.val<zB->x q=x0 q:=fun q hq=>by
     dsimp only[x];rw[Phase2.setBits_apply_ne qs v (enc t) q (hnoQ q (Or.inl (by omega)))]
     dsimp only[enc];exact z62 x0 q (Or.inl hq)
   have hx_ws:∀ q:Fin w,z'<=q.val->x q=0:=fun q hq=>by
     dsimp only[x];rw[Phase2.setBits_apply_ne qs v (enc t) q (hnoQ q (Or.inr hq))]
     dsimp only[enc];rw[z62 x0 q (Or.inr (by omega))];exact hclean q (by omega)
   have hx_bus:∀ a0,a0+W<=zB->readBus x a0 W=readBus x0 a0 W:=fun a0 ha0=>
     readNat_congr fun i hi=>by
       rw[liftBits_lt x (by omega),liftBits_lt x0 (by omega)];exact hx_lt ⟨a0+i,by omega⟩ (by dsimp;omega)
   have hx_z:readBus x zB W=a ^ t.val % Xv:=by
     have h1:readBus x zB W=readBus (enc t) zB W:=readNat_congr fun i hi=>by
       rw[liftBits_lt x (by omega),liftBits_lt (enc t) (by omega)]
       exact Phase2.setBits_apply_ne qs v (enc t) ⟨zB+i,by omega⟩ (hnoQ _ (Or.inl (by dsimp;omega)))
     rw[h1];dsimp only[enc]
     rw[readBus_writeNat (by omega),Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega))]
   have hx_q:x ⟨(qs idx).val,by omega⟩=v idx:=by
     have:(⟨(qs idx).val,by omega⟩:Fin w)=qs idx:=Fin.ext rfl
     rw[this];exact Phase2.setBits_apply_eq qs hinj_q v (enc t) idx
   have hbk:=q95 hsB hz'sB (by omega) (by omega) hq_lt (by omega) (by omega) (by omega)
     (by omega) (Or.inr hq_ge) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hX)
     (Or.inl hz0) (Or.inl hz1) (hUv idx) x
     (by rw[hx_lt ⟨z0,by omega⟩ hz0];exact hx0)
     (by rw[hx_lt ⟨z1,by omega⟩ hz1];exact hx1)
     (fun p hp _=>hx_ws p hp) (fun p hp _=>hx_ws p (by omega))
     (by rw[hx_bus X hX];exact h2X)
     (by rw[hx_bus X hX,hx_bus (sqStart+jOf idx*z76 W - 2*W) (by omega),
             hx_bus (sqStart+jOf idx*z76 W - W) (by omega)];exact hgm (jOf idx) hj)
   change runQ (toQGateList (Uraw idx) (hUv idx)) (ket x)=_
   rw[hbk,hx_q,hx_z,hx_bus X hX,hx_bus (sqStart+jOf idx*z76 W - 2*W) (by omega),hmpow (jOf idx) hj]
   change ket (writeNat zB W (if v idx=1/\a ^ t.val % Xv<Xv then
     (a ^ 2 ^ jOf idx % Xv*(a ^ t.val % Xv)) % Xv else a ^ t.val % Xv) x)=_
   rcases (by decide:∀ b:Fin 2,b=0\/b=1) (v idx) with hv0 | hv1
   . simp only[hv0,show (0:Fin 2)≠1 by decide,false_and,↓reduceIte]
     rw[← hx_z,writeNat_readBus]
   . simp only[hv1,show (1:Fin 2)≠0 by decide,true_and,
       Nat.mod_lt _ (by omega:0<Xv),↓reduceIte]
     have hpow_step:(a ^ 2 ^ jOf idx % Xv*(a ^ t.val % Xv)) % Xv=a ^ ((t.val+step idx) % r) % Xv:=by
       have hstepE:step idx=2 ^ jOf idx:=rfl
       rw[hstepE,← Nat.mul_mod,← pow_add,add_comm (2 ^ jOf idx) t.val]
       have hdm:=(Nat.div_add_mod (t.val+2 ^ jOf idx) r).symm
       conv_lhs=>rw[hdm,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,hpow,one_pow,
         Nat.mod_eq_of_lt (by omega:1<Xv),one_mul,Nat.mod_mod]
     rw[hpow_step];apply congrArg ket;funext q
     by_cases hqz:zB<=q.val/\q.val<zB+W
     . rw[Phase2.setBits_apply_ne qs v _ q (hnoQ q (Or.inl (by omega)))]
       simp only[writeNat,writeSlice,enc,dite_eq_left hqz]
     . rw[z62 x q (by omega)]
       by_cases hex:∃ i,q=qs i
       . obtain⟨i,rfl⟩:=hex
         dsimp only[x]
         rw[Phase2.setBits_apply_eq qs hinj_q,Phase2.setBits_apply_eq qs hinj_q]
       . push Not at hex
         dsimp only[x]
         rw[Phase2.setBits_apply_ne qs v _ q hex,Phase2.setBits_apply_ne qs v _ q hex]
         dsimp only[enc];rw[z62 x0 q (by omega),z62 x0 q (by omega)]
 let Pbits:Bits m->Prop:=fun v=>
   z20 W L a Xv (Phase2.kitaevDecode L
     (fun j=>∑ k:Fin K,if v ⟨j.val*K+k.val,by
       have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega⟩=0 then 1 else 0)
     (fun j=>∑ k:Fin K,if v ⟨L*K+j.val*K+k.val,by
       have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega⟩=0 then 1 else 0) K)
 have hGeq:toQGateList (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) hv =
     (List.ofFn fun idx:Fin m=>
       if isSin idx then Phase2.sinGadget (qs idx) (U idx) else Phase2.cosGadget (qs idx) (U idx)).flatten:=by
   let Graw:Fin m->List RawQGate:=fun idx=>
     if isSin idx then
       ((([.H (qs idx).val] ++ Uraw idx) ++ List.replicate 6 (.T (qs idx).val)) ++ [.H (qs idx).val])
     else
       (([.H (qs idx).val] ++ Uraw idx) ++ [.H (qs idx).val])
   have heqRaw:z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin] =
       (List.ofFn Graw).flatten:=by
     dsimp only[z40,qSeq,qIter,z32,z25,qH,qT6,QBlock.comp]
     simp only[nA,nS,nM,nK,vSqS,r0,rS,List.tail_cons]
     rw[q21 L K]
     apply congrArg List.flatten;refine List.ext_getElem (by simp[m]) fun i h1 h2=>?_
     rw[List.getElem_ofFn,List.getElem_ofFn]
     dsimp only[Graw,isSin,Uraw,jOf,qs]
     by_cases hi:i<L*K
     . have hnot:¬ L*K<=i:=by omega
       have hdm:i / K*K+i % K=i:=Nat.div_add_mod' i K
       simp only[hi,hnot,decide_false,Bool.false_eq_true,↓reduceIte,↓reduceDIte]
       rw[show pCos+i / K*K+i % K=pCos+i by omega]
     . have hle:L*K<=i:=by omega
       have hdm:(i - L*K) / K*K+(i - L*K) % K=i - L*K:=Nat.div_add_mod' (i - L*K) K
       simp only[hi,hle,decide_true,↓reduceIte,↓reduceDIte]
       rw[show pSin+(i - L*K) / K*K+(i - L*K) % K=pSin+(i - L*K) by omega]
   have hvg:QValid w (List.ofFn Graw).flatten:=heqRaw ▸ hv
   rw[z67 heqRaw hv hvg]
   have hfl:∀{k:ℕ} (F:Fin k->List RawQGate) (G:Fin k->List (QGate w))
       (hF:QValid w (List.ofFn F).flatten)
       (h1:∀(i:Fin k) (hv:QValid w (F i)),toQGateList (F i) hv=G i),
       toQGateList (List.ofFn F).flatten hF=(List.ofFn G).flatten:=by
     intro k
     induction k with
     | zero=>intro _ _ _ _;rfl
     | succ k ih=>
       intro F G hF h1
       have hFl:(List.ofFn F).flatten=F 0 ++ (List.ofFn (fun i:Fin k=>F i.succ)).flatten:=by
         rw[List.ofFn_succ,List.flatten_cons]
       have hGl:(List.ofFn G).flatten=G 0 ++ (List.ofFn (fun i:Fin k=>G i.succ)).flatten:=by
         rw[List.ofFn_succ,List.flatten_cons]
       rw[hGl,z67 hFl hF (hFl ▸ hF),z22,h1 0 _,
           ih (fun i=>F i.succ) (fun i=>G i.succ) _ (fun i hv=>h1 i.succ hv)]
   have hOne:∀(idx:Fin m) (hv':QValid w (Graw idx)),
       toQGateList (Graw idx) hv' =
         if isSin idx=true then Phase2.sinGadget (qs idx) (U idx) else Phase2.cosGadget (qs idx) (U idx):=by
     intro idx hv'
     cases hs:isSin idx
     . have he:Graw idx=([.H (qs idx).val] ++ Uraw idx) ++ [.H (qs idx).val]:=by
         dsimp only[Graw];rw[hs];rfl
       rw[z67 he hv' (he ▸ hv'),z22,z22,z31 (Uraw idx) _ (hUv idx)]
       simp only[Bool.false_eq_true,↓reduceIte,Phase2.cosGadget,U];rfl
     . have he:Graw idx=((([.H (qs idx).val] ++ Uraw idx) ++ List.replicate 6 (.T (qs idx).val)) ++ [.H (qs idx).val]):=by
         dsimp only[Graw];rw[hs];rfl
       rw[z67 he hv' (he ▸ hv'),z22,z22,z22,z31 (Uraw idx) _ (hUv idx)]
       simp only[↓reduceIte,Phase2.sinGadget,U]
       have ht6:∀ hv6,toQGateList (List.replicate 6 (.T (qs idx).val)) hv6=List.replicate 6 (.T (qs idx)):=fun _=>rfl
       rw[ht6];rfl
   exact hfl Graw _ hvg hOne
 have hPmatch:∀ y:Bits w,
     z20 W L a Xv (z43 L K pCos pSin y)↔Pbits (fun i=>y (qs i)):=by
   intro y;dsimp only[Pbits,z43]
   have hC:∀ j:Fin L,∀ k:Fin K,
       liftBits y (pCos+j.val*K+k.val) =
       y (qs ⟨j.val*K+k.val,by
         have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega⟩):=fun j k=>by
     have hlt:j.val*K+k.val<L*K:=by
       have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega
     rw[liftBits_lt y (by omega)]
     apply congrArg y;apply Fin.ext;dsimp[qs];rw[dite_eq_left hlt];dsimp;omega
   have hS:∀ j:Fin L,∀ k:Fin K,
       liftBits y (pSin+j.val*K+k.val) =
       y (qs ⟨L*K+j.val*K+k.val,by
         have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega⟩):=fun j k=>by
     have hlt:j.val*K+k.val<L*K:=by
       have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega
     rw[liftBits_lt y (by omega)]
     apply congrArg y;apply Fin.ext;dsimp[qs];rw[dite_eq_right (by omega:¬ L*K+j.val*K+k.val<L*K)];dsimp;omega
   simp only[hC,hS]
 have hmarg:=Phase2.kitaev_parseval_marginal hr0 qs hinj_q enc hinj_e hzero step isSin U
   (fun i v t hv0=>by rw[hUact i v t,ite_eq_left hv0])
   (fun i v t hv1=>by rw[hUact i v t,ite_eq_right (by rw[hv1];decide)]) Pbits
 dsimp only at hmarg
 rw[henc0,← hGeq] at hmarg
 have hpe:probEvent (fun y=>z20 W L a Xv (z43 L K pCos pSin y))
     (runQ (toQGateList (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) hv) (ket x0)) =
     (1 / (r:ℝ))*∑ s:Fin r,∑ v:Bits m,if Pbits v then ∏ i:Fin m,Phase2.kitaevProb r s.val (step i) (isSin i) (v i) else 0:=by
   rw[← hmarg];unfold probEvent;exact Finset.sum_congr rfl fun y _=>by simp[hPmatch y]
 rw[hpe]
 have hdivK:∀ a b:ℕ,b<K->(a*K+b) / K=a:=fun a b hb=>by
   rw[mul_comm a K,Nat.mul_add_div hKpos,Nat.div_eq_of_lt hb,add_zero]
 have hmodK:∀ a b:ℕ,b<K->(a*K+b) % K=b:=fun a b hb=>by
   rw[Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hb]
 let eFlat:(Fin (2*L)->Bits K) ≃ Bits m:=
   { toFun:=fun vs idx=>vs ⟨idx.val / K,(Nat.div_lt_iff_lt_mul hKpos).mpr idx.isLt⟩ ⟨idx.val % K,Nat.mod_lt _ hKpos⟩
     invFun:=fun v i k=>v ⟨i.val*K+k.val,by
       have:=Nat.mul_le_mul_right K (show i.val+1<=2*L by omega);rw[add_mul,one_mul] at this
       exact by dsimp[m];omega⟩
     left_inv:=fun vs=>funext fun i=>funext fun k=>by
       simp[hdivK i.val k.val k.isLt,hmodK i.val k.val k.isLt]
     right_inv:=fun v=>funext fun idx=>by
       apply congrArg v;apply Fin.ext;exact Nat.div_add_mod' idx.val K }
 let eIdx:Fin (2*L) × Fin K ≃ Fin m:=
   { toFun:=fun ik=>⟨ik.1.val*K+ik.2.val,by
       have:=Nat.mul_le_mul_right K (show ik.1.val+1<=2*L by omega);rw[add_mul,one_mul] at this
       exact by dsimp[m];omega⟩
     invFun:=fun idx=>(⟨idx.val / K,(Nat.div_lt_iff_lt_mul hKpos).mpr idx.isLt⟩,⟨idx.val % K,Nat.mod_lt _ hKpos⟩)
     left_inv:=fun ⟨i,k⟩=>Prod.ext (Fin.ext (hdivK i.val k.val k.isLt)) (Fin.ext (hmodK i.val k.val k.isLt))
     right_inv:=fun idx=>Fin.ext (Nat.div_add_mod' idx.val K) }
 have hsumEq:∀ s:Fin r,
     (∑ v:Bits m,if Pbits v then ∏ idx:Fin m,Phase2.kitaevProb r s.val (step idx) (isSin idx) (v idx) else 0) =
     (∑ vs:Fin (2*L)->Bits K,
       if (let g:=Phase2.cfExtractFn (2*W) (Phase2.kitaevDec L K vs) (2 ^ (L+1)) a Xv;1<g/\g<Xv/\g ∣ Xv)
       then Phase2.jointBernWeight (Phase2.kitaevPs r L s.val) vs else 0):=by
   intro s
   rw[← Fintype.sum_equiv eFlat]
   intro vs
   have hPvs:Pbits (eFlat vs)↔(let g:=Phase2.cfExtractFn (2*W) (Phase2.kitaevDec L K vs) (2 ^ (L+1)) a Xv;1<g/\g<Xv/\g ∣ Xv):=by
     dsimp only[Pbits,z20,Phase2.kitaevDec,Phase2.countZeros]
     have hef:∀ idx:Fin m,eFlat vs idx =
         vs ⟨idx.val / K,(Nat.div_lt_iff_lt_mul hKpos).mpr idx.isLt⟩ ⟨idx.val % K,Nat.mod_lt _ hKpos⟩:=fun _=>rfl
     have h1:∀(j:Fin L) (k:Fin K) (hA hB),
         vs ⟨(j.val*K+k.val) / K,hA⟩ ⟨(j.val*K+k.val) % K,hB⟩=vs ⟨j.val,by omega⟩ k:=fun j k _ _=>
       congr (congrArg vs (Fin.ext (hdivK j.val k.val k.isLt))) (Fin.ext (hmodK j.val k.val k.isLt))
     have h2:∀(j:Fin L) (k:Fin K) (hA hB),
         vs ⟨(L*K+j.val*K+k.val) / K,hA⟩ ⟨(L*K+j.val*K+k.val) % K,hB⟩=vs ⟨L+j.val,by omega⟩ k:=fun j k _ _=>by
       have he:L*K+j.val*K+k.val=(L+j.val)*K+k.val:=by ring
       have hq':(L*K+j.val*K+k.val) / K=L+j.val:=by rw[he];exact hdivK (L+j.val) k.val k.isLt
       have hr':(L*K+j.val*K+k.val) % K=k.val:=by rw[he];exact hmodK (L+j.val) k.val k.isLt
       exact congr (congrArg vs (Fin.ext hq')) (Fin.ext hr')
     simp only[hef,h1,h2]
   have hPrd:∏ idx:Fin m,Phase2.kitaevProb r s.val (step idx) (isSin idx) (eFlat vs idx) =
       Phase2.jointBernWeight (Phase2.kitaevPs r L s.val) vs:=by
     rw[← Fintype.prod_equiv eIdx (fun ik=>Phase2.kitaevProb r s.val (step (eIdx ik)) (isSin (eIdx ik)) (eFlat vs (eIdx ik))) _ (fun _=>rfl)]
     rw[Fintype.prod_prod_type]
     unfold Phase2.jointBernWeight Phase2.bernWeight
     refine Finset.prod_congr rfl fun i _=>Finset.prod_congr rfl fun k _=>?_
     have hq:=hdivK i.val k.val k.isLt
     have hr':=hmodK i.val k.val k.isLt
     have hev:(eIdx (i,k)).val=i.val*K+k.val:=rfl
     have hflt:eFlat vs (eIdx (i,k))=vs i k:=by
       dsimp only[eFlat,eIdx];exact congr (congrArg vs (Fin.ext hq)) (Fin.ext hr')
     rw[hflt]
     have hstepE:step (eIdx (i,k))=if i.val<L then 2 ^ i.val else 2 ^ (i.val - L):=by
       dsimp only[step,jOf];rw[hev]
       by_cases hi:i.val<L
       . have hlt:i.val*K+k.val<L*K:=by
           have:=Nat.mul_le_mul_right K (show i.val+1<=L by omega);rw[add_mul,one_mul] at this;omega
         simp only[hlt,hi,↓reduceIte,hq]
       . have hge0:L*K<=i.val*K:=Nat.mul_le_mul_right K (by omega)
         have hnot:¬ i.val*K+k.val<L*K:=by omega
         have hq2:(i.val*K+k.val - L*K) / K=i.val - L:=by
           rw[show i.val*K+k.val - L*K=(i.val - L)*K+k.val by rw[Nat.sub_mul];omega]
           exact hdivK (i.val - L) k.val k.isLt
         simp only[hnot,hi,↓reduceIte,hq2]
     have hsinE:isSin (eIdx (i,k))=decide (¬ i.val<L):=by
       dsimp only[isSin];rw[hev]
       by_cases hi:i.val<L
       . have hlt:i.val*K+k.val<L*K:=by
           have:=Nat.mul_le_mul_right K (show i.val+1<=L by omega);rw[add_mul,one_mul] at this;omega
         have hnot:¬ L*K<=i.val*K+k.val:=by omega
         simp[hi,hnot]
       . have hge:L*K<=i.val*K+k.val:=Nat.le_trans (Nat.mul_le_mul_right K (by omega)) (Nat.le_add_right _ _)
         simp[hi,hge]
     rw[hstepE,hsinE]
     dsimp only[Phase2.kitaevProb,Phase2.kitaevPs]
     by_cases hi:i.val<L
     . simp only[hi,not_true_eq_false,decide_false,↓reduceIte]
       generalize vs i k=b;fin_cases b <;> (dsimp only;push_cast;ring)
     . simp only[hi,not_false_eq_true,decide_true,↓reduceIte]
       generalize vs i k=b;fin_cases b <;> (dsimp only;push_cast;ring)
   simp only[hPvs,hPrd]
 simp only[hsumEq]
 exact q1 hW hL hK hXlt hX3 hcop hr1 hrX hrev hpow hne1 hnen1
def ePost1 (w l k:NE):NE:=eKit w l k+eCf w
def z66 (W L K:ℕ):ℕ:=kitL W L K+cfL W
@[simp] lemma vPost1 (w l k v):(ePost1 w l k).val v=z66 (w.val v) (l.val v) (k.val v):=rfl
def ePost2 (w:NE):NE:=eDm w+51*w+18
def z56 (W:ℕ):ℕ:=dmL W+51*W+18
@[simp] lemma vPost2 (w v):(ePost2 w).val v=z56 (w.val v):=rfl
def ePost (w l k:NE):NE:=ePost1 w l k+ePost2 w
def z71 (W L K:ℕ):ℕ:=z66 W L K+z56 W
@[simp] lemma vPost (w l k v):(ePost w l k).val v=z71 (w.val v) (l.val v) (k.val v):=rfl
abbrev z57 (v:Env):Prop:=
 P2 v/\1<=R 4 v/\B 6 3 v/\B 7 3 v /\
 R 8 v+R 4 v*R 5 v<=R 0 v/\R 9 v+R 4 v*R 5 v<=R 0 v /\
 B 10 3 v/\B 11 3 v/\B 12 3 v/\B 13 3 v/\B 14 3 v
def uPost1:UB z57 (R 0):=
 let p0:=v0+eKit v3 v4 v5
 uS (uC (u0 ubKitaevDecode (a8 v1 v2 v3 v4 v5 v6 v8 v9) (fun _ h=>by simp[z57] at h ⊢;omega))
   ubCFExtract (a7 v1 v2 v3 (p0 - v3 - 2) v7 v10 v12) (fun _ h=>by simp[z57,p0,kitL,krL,quadL] at h ⊢;omega))
   (ePost1 v3 v4 v5) (fun _=>by simp[z66])
@[simp] lemma uPost1_len (v):uPost1.len v=z66 (R 3 v) (R 4 v) (R 5 v):=rfl
def uPost2:UB (fun v=>P2 v/\B 4 3 v/\B 5 3 v/\B 6 3 v/\B 7 3 v/\B 8 3 v) (R 0):=
 let p2:=v0+42*v3+9+eDm v3
 uS (uC (uC (uC (uC (uC (uC (uC (u0 ubLt (a4 v2 v3 v7 v5))
   ubMux (a4 v3 (v0+12*v3+2) v5 v4))
   ubLt (a4 v2 v3 v7 (v0+17*v3+3)))
   ubLt (a4 v2 v3 (v0+17*v3+3) v6))
   ubDivMod (a4 v2 v3 v6 (v0+17*v3+3)))
   ubZeroTest (a3 v1 v3 (p2 - v3)) (fun _ h=>by simp[p2,dmL] at h ⊢;omega))
   uA4 (a4 (v0+30*v3+5) (v0+42*v3+8) (p2+3*v3+2) (p2+3*v3+2))
     (fun _ _=>by simp[p2];omega))
   ubMux (a4 v3 (p2+3*v3+8) (v0+17*v3+3) v8) (fun _ h=>by simp[p2] at h ⊢;omega))
   (ePost2 v3) (fun _=>by simp[z56];omega)
@[simp] lemma uPost2_len (v):uPost2.len v=z56 (R 3 v):=rfl
def z10:UB z57 (R 0):=
 uS (uC uPost1 uPost2 (a8 v1 v2 v3 (v0+ePost1 v3 v4 v5 - v3) v11 v12 v13 v14)
   (fun _ h=>by simp[z57,z66,cfL] at h ⊢;omega))
   (ePost v3 v4 v5) (fun _=>by simp[z71])
@[simp] lemma ubTrialPost_len (v):z10.len v=z71 (R 3 v) (R 4 v) (R 5 v):=rfl
lemma q64 {w:ℕ->Fin 2}
   {b z0 z1 W L K kBus qBus pCos pSin aMod directCand X oneBus prevBestU:ℕ}
   (hz0:w z0=0) (hz1:w z1=1) (hL1:1<=L) (hLW:L+1<W) (hK:2*K<2 ^ W)
   (hkB:V w W kBus=K) (hqB:V w W qBus=2 ^ (L+1)) (hQcap:2*(2 ^ (L+1)+1)<2 ^ W)
   (h1B:V w W oneBus=1) (h2X:2*V w W X<=2 ^ W)
   (h:HB w b (z10.code [b,z0,z1,W,L,K,kBus,qBus,pCos,pSin,aMod,directCand,X,oneBus,prevBestU])) :
   (V w W (b+z71 W L K - W)=V w W prevBestU \/
     (1<V w W (b+z71 W L K - W)/\V w W (b+z71 W L K - W)<V w W X /\
      V w W (b+z71 W L K - W) ∣ V w W X)) /\
   (0<V w W prevBestU->0<V w W (b+z71 W L K - W)) /\
   (1<V w W X ->
     let dec:=Phase2.kitaevDecode L
       (fun j=>∑ k:Fin K,if w (pCos+j.val*K+k.val)=0 then 1 else 0)
       (fun j=>∑ k:Fin K,if w (pSin+j.val*K+k.val)=0 then 1 else 0) K
     let cand:=if 1<V w W directCand then V w W directCand
       else Phase2.cfExtractFn (2*W) dec (2 ^ (L+1)) (V w W aMod) (V w W X)
     1<cand/\cand<V w W X/\cand ∣ V w W X ->
     V w W (b+z71 W L K - W)=cand/\0<V w W (b+z71 W L K - W)):=by
 have hh:=h
 dsimp only[z10,uS] at hh
 have ⟨hP1,hP2⟩:=hs hh
 simp only[uPost1_len,nA,nS,vPost1,r0,rS] at hP1 hP2
 dsimp only[uPost1,uS] at hP1
 have ⟨h0',h1⟩:=h0c hP1
 simp only[ubKitaevDecode_len,nA,nS,nK,vKit,r0,rS] at h0' h1
 dsimp only[uPost2,uS] at hP2
 have ⟨hP2,h9⟩:=hs hP2;have ⟨hP2,h8⟩:=hs hP2;have ⟨hP2,h7⟩:=hs hP2
 have ⟨hP2,h6⟩:=hs hP2;have ⟨hP2,h5⟩:=hs hP2;have ⟨hP2,h4⟩:=hs hP2
 have ⟨h2,h3⟩:=h0c hP2
 simp only[uC_len,u0_len,ubLt_len,ubMux_len,ubDivMod_len,ubZeroTest_len,uA4_len,
   nA,nS,nM,nK,vDm,r0,rS] at h2 h3 h4 h5 h6 h7 h8 h9
 set p0:=b+kitL W L K
 set p1:=b+z66 W L K
 set p2:=p1+42*W+9+dmL W
 have hdec:=rE (p0 - W - 2) (ubKitaevDecode_sat hz0 hz1 hL1 hLW hK hkB h0'.val) rfl
 rw[q36] at hdec
 have hhd:=ubLt_sat hz1 h2.val;rw[h1B] at hhd
 have hcand:=rE (p1+17*W+3) (ubMux_sat h3.val) (by omega)
 rw[hhd] at hcand;simp only[f1] at hcand
 have hc1:=wE (p1+30*W+5) (ubLt_sat hz1 h4.val) (by omega)
 rw[h1B] at hc1
 have hcX:=wE (p1+42*W+8) (ubLt_sat hz1 h5.val) (by omega)
 have hrz:=wE (p2+3*W+2) (ubZeroTest_sat hz0 h7.val).2 (by dsimp[p2];omega)
 have hval:=wE (p2+3*W+8) (uA4_sat h8.val) (by dsimp[p2];omega)
 have hout:=rE (b+z71 W L K - W) (ubMux_sat h9.val) (by dsimp[z71,z56,p2,p1];omega)
 have hval_iff:w (p2+3*W+8)=1 ↔
     1<V w W (p1+17*W+3)/\V w W (p1+17*W+3)<V w W X /\
     V w W (p1+17*W+3) ∣ V w W X:=by
   simp only[hval,hc1,hcX,hrz,f1]
   constructor
   . rintro ⟨h1',h2',h3',_⟩
     have hdm:=(ubDivMod_sat hz1 (by omega) (by omega) h6.val).2
     have hrem:=rE (p2 - W) hdm (by dsimp[p2,dmL];omega)
     rw[hrem] at h3'
     exact⟨h1',h2',Nat.dvd_of_mod_eq_zero h3'⟩
   . rintro ⟨h1',h2',h3'⟩
     have hdm:=(ubDivMod_sat hz1 (by omega) (by omega) h6.val).2
     have hrem:=rE (p2 - W) hdm (by dsimp[p2,dmL];omega)
     have hmod0:V w W (p2 - W)=0:=by rw[hrem];exact Nat.mod_eq_zero_of_dvd h3'
     exact⟨h1',h2',hmod0,hmod0⟩
 refine⟨?_,?_,?_⟩
 . rw[hout];split_ifs with hv'
   . exact Or.inr (hval_iff.mp hv')
   . exact Or.inl rfl
 . intro hp;rw[hout];split_ifs with hv'
   . have:=(hval_iff.mp hv').1;omega
   . exact hp
 . intro hX1;dsimp only;intro hgoodC
   have hcf:=rE (p1 - W) (ubCFExtract_sat hz0 hz1 hX1 h2X (by rw[hqB];exact hQcap) h1.val)
     (by dsimp[p1,z66];omega)
   rw[hdec,hqB,q46] at hcf
   rw[hcf] at hcand
   have hv1:w (p2+3*W+8)=1:=hval_iff.mpr (by rw[hcand];exact hgoodC)
   rw[hout,ite_eq_left hv1,hcand]
   exact⟨rfl,by omega⟩
lemma q22 {w:ℕ} {E₁ E₂:Bits w->Prop} [DecidablePred E₁] [DecidablePred E₂]
   (ψ:Amp w) (h:∀ y,ψ y≠0->E₁ y->E₂ y):probEvent E₁ ψ<=probEvent E₂ ψ:=by
 unfold probEvent
 refine Finset.sum_le_sum fun y _=>?_
 by_cases hy:ψ y=0
 . simp[hy]
 . by_cases h1:E₁ y
   . simp[h1,h y hy h1]
   . simp only[h1,↓reduceIte];split_ifs <;> simp[Complex.normSq_nonneg]
lemma q12 {w:ℕ} {E:Bits w->Prop} [DecidablePred E]
   (ψ:Amp w) (h:∀ y,ψ y≠0->¬ E y):probEvent E ψ=0:=by
 unfold probEvent
 refine Finset.sum_eq_zero fun y _=>?_
 by_cases hy:ψ y=0
 . simp[hy]
 . simp[h y hy]
lemma q93 (l:Word):toNatWord l<2 ^ l.length:=by
 induction l with
 | nil=>simp[toNatWord]
 | cons b l ih=>
   rw[toNatWord,List.foldr_cons,List.length_cons,pow_succ']
   change 2*toNatWord l+(bif b then 1 else 0)<2*2 ^ l.length
   cases b <;> (dsimp only[Bool.cond_true,Bool.cond_false];omega)
lemma q31 {w:ℕ} {S₁ S₂:Fin w->Prop} (h:∀ q,S₁ q->S₂ q)
   {g:QGate w} (hg:PreservesCtrl S₂ g):PreservesCtrl S₁ g:=by
 cases g <;> exact fun hc=>hg (h _ hc)
lemma q63 {w₁ w₂:ℕ} (h:w₁=w₂) (x:Bits w₁) (q:Fin w₂) :
   cast (congrArg Bits h) x q=x ⟨q.val,h.symm ▸ q.isLt⟩:=by
 cases h;rfl
lemma q42 {w₁ w₂:ℕ} (h:w₁=w₂) (q:ℕ) (hq1:q<w₁) (hq2:q<w₂)
   (gs:List RawQGate) (hv1:QValid w₁ gs) (hv2:QValid w₂ gs) (x:Bits w₁) :
   probOne ⟨q,hq1⟩ (runQ (toQGateList gs hv1) (ket x)) =
     probEvent (fun y:Bits w₂=>y ⟨q,hq2⟩=1)
       (runQ (toQGateList gs hv2) (ket (cast (congrArg Bits h) x))):=by
 cases h;rw[probOne_eq_probEvent,z31 gs hv1 hv2];rfl
lemma q83 {w:ℕ} {P:Env->Prop} (B:UB P (R 0)) {b:ℕ} {rest:Env}
   (hP:P (b :: rest)) (hf:b+B.len (b :: rest)<=w) :
   QValid w ((qUBlock B).gates (b :: rest)):=by
 dsimp only[qUBlock]
 exact qValid_toRaw (B.code (b :: rest)) (B.prior _ hP) (by rw[B.len_eq];exact hf)
lemma q51 {P:Env->Prop} (B:UB P (R 0)) {b:ℕ} {rest:Env} {Act:ℕ->Prop}
   (hAct:∀ k,b<=k->k<b+B.len (b :: rest)->Act k) :
   ∀ g ∈ (qUBlock B).gates (b :: rest),g.WritesTo Act:=by
 dsimp only[qUBlock]
 exact toRaw_writesTo (B.code (b :: rest)) Act (fun k h1 h2=>hAct k h1 (by rw[← B.len_eq];exact h2))
lemma z12 {w:ℕ} {P:Env->Prop} (B:UB P (R 0)) {b:ℕ} {rest:Env}
   (hP:P (b :: rest)) (hf:b+B.len (b :: rest)<=w)
   (hv:QValid w ((qUBlock B).gates (b :: rest))) (x:Bits w)
   (hc:∀ q:Fin w,b<=q.val->q.val<b+B.len (b :: rest)->x q=0) :
   ∃ y:Bits w,
     runQ (toQGateList ((qUBlock B).gates (b :: rest)) hv) (ket x)=ket y /\
     (∀ q:Fin w,q.val<b\/b+B.len (b :: rest)<=q.val->y q=x q) /\
     HB (liftBits y) b (B.code (b :: rest)):=by
 have hp:=B.prior (b :: rest) hP
 have hf':b+(B.code (b :: rest)).length<=w:=by rw[B.len_eq];exact hf
 refine⟨runNand (toNands b (B.code (b :: rest)) hp hf') x,?_,?_,?_⟩
 . dsimp only[qUBlock] at hv ⊢
   rw[z33 (B.code (b :: rest)) hp hf' hv]
   exact toNands_runQ (B.code (b :: rest)) hp hf' x (fun q h1 h2=>hc q h1 (by rw[← B.len_eq];exact h2))
 . intro q hq
   exact toNands_runNand_outside (B.code (b :: rest)) hp hf' x q (by rw[B.len_eq];exact hq)
 . exact⟨toNands_runNand_satB (B.code (b :: rest)) hp hf' x⟩
lemma q94 {w:ℕ} {P:Env->Prop} (B:UB P (R 0)) {b:ℕ} {rest:Env}
   (hP:P (b :: rest)) (hf:b+B.len (b :: rest)<=w)
   (hv:QValid w ((qUBlock B).gates (b :: rest))) (ψ:Amp w)
   (hc:∀ x:Bits w,ψ x≠0->∀ q:Fin w,b<=q.val->q.val<b+B.len (b :: rest)->x q=0) :
   ∀ y:Bits w,runQ (toQGateList ((qUBlock B).gates (b :: rest)) hv) ψ y≠0 ->
     ∃ x:Bits w,ψ x≠0 /\
       (∀ q:Fin w,q.val<b\/b+B.len (b :: rest)<=q.val->y q=x q) /\
       HB (liftBits y) b (B.code (b :: rest)):=by
 intro y hy
 obtain⟨x,hx,hxy⟩:=runQ_support _ ψ y hy
 obtain⟨z,hrun,hout,hsat⟩:=z12 B hP hf hv x (hc x hx)
 rw[hrun] at hxy
 have heq:y=z:=by by_contra hne;simp[ket,hne] at hxy
 subst heq
 exact⟨x,hx,hout,hsat⟩
lemma q10 {w:ℕ} {P:Env->Prop} (B:UB P (R 0)) {b:ℕ} {rest:Env}
   (hP:P (b :: rest)) (hf:b+B.len (b :: rest)<=w)
   (hv:QValid w ((qUBlock B).gates (b :: rest))) (ψ:Amp w)
   (E:Bits w->Prop) [DecidablePred E]
   (hc:∀ x:Bits w,ψ x≠0->∀ q:Fin w,b<=q.val->q.val<b+B.len (b :: rest)->x q=0) :
   probEvent E (runQ (toQGateList ((qUBlock B).gates (b :: rest)) hv) ψ) =
     probEvent (fun x=>E (runNand (toNands b (B.code (b :: rest)) (B.prior _ hP) (by rw[B.len_eq];exact hf)) x)) ψ:=by
 have hp:=B.prior (b :: rest) hP
 have hf':b+(B.code (b :: rest)).length<=w:=by rw[B.len_eq];exact hf
 dsimp only[qUBlock] at hv ⊢
 rw[z33 (B.code (b :: rest)) hp hf' hv]
 exact q41 (B.code (b :: rest)) hp hf' ψ E
   (fun x hx q h1 h2=>hc x hx q h1 (by rw[← B.len_eq];exact h2))
lemma q40 {w:ℕ} {P:Env->Prop} (B:UB P (R 0)) {b:ℕ} {rest:Env}
   (hP:P (b :: rest)) (hf:b+B.len (b :: rest)<=w)
   (hv:QValid w ((qUBlock B).gates (b :: rest))) (ψ:Amp w)
   (E₁ E₂:Bits w->Prop) [DecidablePred E₁] [DecidablePred E₂]
   (hc:∀ x:Bits w,ψ x≠0->∀ q:Fin w,b<=q.val->q.val<b+B.len (b :: rest)->x q=0)
   (himp:∀ x y:Bits w,ψ x≠0->E₁ x ->
     (∀ q:Fin w,q.val<b\/b+B.len (b :: rest)<=q.val->y q=x q) ->
     HB (liftBits y) b (B.code (b :: rest))->E₂ y) :
   probEvent E₁ ψ<=probEvent E₂ (runQ (toQGateList ((qUBlock B).gates (b :: rest)) hv) ψ):=by
 rw[q10 B hP hf hv ψ E₂ hc]
 exact q22 ψ fun x hx h1=>himp x _ hx h1
   (fun q hq=>toNands_runNand_outside _ _ _ x q (by rw[B.len_eq];exact hq))
   ⟨toNands_runNand_satB _ _ _ x⟩
lemma q62 {w:ℕ} {P:Env->Prop} (B:UB P (R 0)) {b:ℕ} {rest:Env}
   (hP:P (b :: rest)) (hf:b+B.len (b :: rest)<=w)
   (hv:QValid w ((qUBlock B).gates (b :: rest))) (ψ:Amp w)
   (E₁ E₂:Bits w->Prop) [DecidablePred E₁] [DecidablePred E₂]
   (hc:∀ x:Bits w,ψ x≠0->∀ q:Fin w,b<=q.val->q.val<b+B.len (b :: rest)->x q=0)
   (himp:∀ x y:Bits w,ψ x≠0 ->
     (∀ q:Fin w,q.val<b\/b+B.len (b :: rest)<=q.val->y q=x q) ->
     HB (liftBits y) b (B.code (b :: rest))->E₂ y->E₁ x) :
   probEvent E₂ (runQ (toQGateList ((qUBlock B).gates (b :: rest)) hv) ψ)<=probEvent E₁ ψ:=by
 rw[q10 B hP hf hv ψ E₂ hc]
 exact q22 ψ fun x hx h2=>himp x _ hx
   (fun q hq=>toNands_runNand_outside _ _ _ x q (by rw[B.len_eq];exact hq))
   ⟨toNands_runNand_satB _ _ _ x⟩ h2
lemma q85 {w b W:ℕ} {x y:Bits w} (hf:b+W<=w)
   (h:∀ q:Fin w,b<=q.val->q.val<b+W->x q=y q) :
   readBus x b W=readBus y b W:=
 readNat_congr fun i hi=>by
   rw[liftBits_lt x (by omega),liftBits_lt y (by omega)]
   exact h ⟨b+i,by omega⟩ (by dsimp;omega) (by dsimp;omega)
def gZ0 (n:ℕ):ℕ:=n
def z85 (n:ℕ):ℕ:=n+1
def gZ1 (n:ℕ):ℕ:=n+1
def gM (n:ℕ):ℕ:=n+2+pW n
def gN (n:ℕ):ℕ:=n+2+3*pW n
def z69 (n:ℕ):ℕ:=n+2+4*pW n
def z79 (n:ℕ):ℕ:=n+2+5*pW n
def gTwo (n:ℕ):ℕ:=n+2+6*pW n
def gQ (n:ℕ):ℕ:=n+2+7*pW n
def gK (n:ℕ):ℕ:=n+2+8*pW n+pK n*(12*pW n+2)
def z59 (n:ℕ):ℕ:=z85 n+hdrL (pW n) (pK n) (z83 n)
def egZ0 (n:NE):NE:=n
def egHdr (n:NE):NE:=n+1
def egZ1 (n:NE):NE:=n+1
def egM (n:NE):NE:=n+2+eW n
def egN (n:NE):NE:=n+2+3*eW n
def egZero (n:NE):NE:=n+2+4*eW n
def egOne (n:NE):NE:=n+2+5*eW n
def egTwo (n:NE):NE:=n+2+6*eW n
def egQ (n:NE):NE:=n+2+7*eW n
def egK (n:NE):NE:=n+2+8*eW n+eK n*(12*eW n+2)
def z39 (n:NE):NE:=egHdr n+eHdr (eW n) (eK n) (eSm1 n)
@[simp] lemma vgZ0 (n v):(egZ0 n).val v=gZ0 (n.val v):=rfl
@[simp] lemma vgHdr (n v):(egHdr n).val v=z85 (n.val v):=rfl
@[simp] lemma vgZ1 (n v):(egZ1 n).val v=gZ1 (n.val v):=rfl
@[simp] lemma vgM (n v):(egM n).val v=gM (n.val v):=rfl
@[simp] lemma vgN (n v):(egN n).val v=gN (n.val v):=rfl
@[simp] lemma vgZero (n v):(egZero n).val v=z69 (n.val v):=rfl
@[simp] lemma vgOne (n v):(egOne n).val v=z79 (n.val v):=rfl
@[simp] lemma vgTwo (n v):(egTwo n).val v=gTwo (n.val v):=rfl
@[simp] lemma vgQ (n v):(egQ n).val v=gQ (n.val v):=rfl
@[simp] lemma vgK (n v):(egK n).val v=gK (n.val v):=rfl
@[simp] lemma vgQBase (n v):(z39 n).val v=z59 (n.val v):=rfl
lemma z11 (n:ℕ) :
   gZ0 n<z59 n/\gZ1 n<z59 n /\
   gM n+pW n<=z59 n/\gN n+pW n<=z59 n /\
   z69 n+pW n<=z59 n/\z79 n+pW n<=z59 n /\
   gTwo n+pW n<=z59 n/\gQ n+pW n<=z59 n /\
   gK n+pW n<=z59 n/\(pS n+2)*pW n<=z59 n:=by
 dsimp only[gZ0,gZ1,gM,gN,z69,z79,gTwo,gQ,gK,z59,z85,hdrL,pS,z83]
 have h1:(2*n+2+2)*pW n=(2*n+1+3)*pW n:=by ring
 have h2:2*(2*n+1+3)*pW n=(2*n+1+3)*pW n+(2*n+1+3)*pW n:=by ring
 omega
structure z28 (word:Word) {w:ℕ} (hfit:z59 word.length<=w) (x:Bits w):Prop where
 z0:x ⟨gZ0 word.length,by have:=(z11 word.length).1;omega⟩=0
 z1:x ⟨gZ1 word.length,by have:=(z11 word.length).2.1;omega⟩=1
 mB:readBus x (gM word.length) (pW word.length)=toNatWord (word.take (word.length / 2))
 nB:readBus x (gN word.length) (pW word.length)=toNatWord (word.drop (word.length / 2))
 zeroB:readBus x (z69 word.length) (pW word.length)=0
 oneB:readBus x (z79 word.length) (pW word.length)=1
 twoB:readBus x (gTwo word.length) (pW word.length)=2
 qB:readBus x (gQ word.length) (pW word.length)=2 ^ (pL word.length+1)
 kB:readBus x (gK word.length) (pW word.length)=pK word.length
lemma z28.of_agree {word:Word} {w:ℕ} {hfit:z59 word.length<=w} {x y:Bits w}
   (hx:z28 word hfit x) (hag:∀ q:Fin w,q.val<z59 word.length->y q=x q) :
   z28 word hfit y:=by
 have hb:=z11 word.length
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . rw[hag _ hb.1];exact hx.z0
 . rw[hag _ hb.2.1];exact hx.z1
 . rw[q85 (by omega) fun q _ h2=>hag q (by omega)];exact hx.mB
 . rw[q85 (by omega) fun q _ h2=>hag q (by omega)];exact hx.nB
 . rw[q85 (by omega) fun q _ h2=>hag q (by omega)];exact hx.zeroB
 . rw[q85 (by omega) fun q _ h2=>hag q (by omega)];exact hx.oneB
 . rw[q85 (by omega) fun q _ h2=>hag q (by omega)];exact hx.twoB
 . rw[q85 (by omega) fun q _ h2=>hag q (by omega)];exact hx.qB
 . rw[q85 (by omega) fun q _ h2=>hag q (by omega)];exact hx.kB
def z64 (n:ℕ):ℕ:=
 (n+1)+z72 (pW n) (pLm1 n)+2*pL n*pK n+z71 (pW n) (pL n) (pK n)
def z52 (n:NE):NE:=
 (n+1)+ePrep (eW n) (eLm1 n)+2*eL n*eK n+ePost (eW n) (eL n) (eK n)
@[simp] lemma vTrialW (n v):(z52 n).val v=z64 (n.val v):=rfl
def z53 (n:ℕ):ℕ:=
 (n+1)+z72 (pW n) (pLm1 n)+z50 (pW n) (pL n) (pK n)+z71 (pW n) (pL n) (pK n)
def z49 (n:NE):NE:=
 (n+1)+ePrep (eW n) (eLm1 n)+eKitGad (eW n) (eL n) (eK n)+ePost (eW n) (eL n) (eK n)
@[simp] lemma vTrialG (n v):(z49 n).val v=z53 (n.val v):=rfl
lemma z17 {w:ℕ} (a b c:List RawQGate) (hv:QValid w ((a ++ b) ++ c))
   (ha:QValid w a) (hb:QValid w b) (hc:QValid w c) :
   toQGateList ((a ++ b) ++ c) hv=toQGateList a ha ++ toQGateList b hb ++ toQGateList c hc:=by
 rw[z22,z22,z31 a _ ha,z31 b _ hb,z31 c _ hc]
abbrev a15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14):=
 nc x0 (a14 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14)
def z19:QBlock:=
 let W:=eW v1;let L:=eL v1;let Lm1:=eLm1 v1;let K:=eK v1
 let pPrep:=v0+(v1+1)
 let pCos:=pPrep+ePrep W Lm1
 let pSin:=pCos+L*K
 let pPost:=pSin+L*K
 let sqStart:=pPrep+eTp1 W+eTp2 W
 let zB:=pCos - W
 let aMod:=pPrep+W+eDm W
 let dirC:=pPrep+eTp1 W+53*W+8
 let prevU:=v0 - W
 let prepA:=a10 pPrep v1 v2 v3 W Lm1 v6 v7 v0 v10
 let kitA:=a12 v4 v2 v3 W L K sqStart zB v5 v10 pCos pSin
 let postA:=a15 pPost v2 v3 W L K v8 v9 pCos pSin aMod dirC v10 v7 prevU
 qSeq (qSeq ((qUBlock q98).comp prepA.fn prepA.ok) (z40.comp kitA.fn kitA.ok))
      ((qUBlock z10).comp postA.fn postA.ok)
def z60:QBlock:=qSeq (z47 v0 (v1+1)) z19
lemma q71 (v:Env) :
   z19.len v=z72 (pW (R 1 v)) (pLm1 (R 1 v)) +
     z50 (pW (R 1 v)) (pL (R 1 v)) (pK (R 1 v))+z71 (pW (R 1 v)) (pL (R 1 v)) (pK (R 1 v)):=by
 dsimp only[z19,qSeq,qUBlock,QBlock.comp]
 simp only[ubTrialPrep_len,qKitaev_len,ubTrialPost_len,vW,vL,vLm1,vK,r0,rS]
lemma qTrial_len (v:Env):z60.len v=z53 (R 1 v):=by
 dsimp only[z60,qSeq]
 rw[q99,q71];dsimp[z53];omega
lemma q56 {w tB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ}
   (hsB:sB+z77 (pW n)<=w) (hz'sB:z'+pW n<=sB)
   (htB:tB+z64 n<=z') (hprev:pW n<=tB)
   (hz0:z0<tB) (hz1:z1<tB) (hzero:zeroBus+pW n<=tB)
   (hone:oneBus+pW n<=tB) (hkB:kBus+pW n<=tB) (hqB:qBus+pW n<=tB)
   (hX:X+pW n<=tB) :
   QValid w (z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]):=by
 dsimp only[z19,qSeq,QBlock.comp]
 simp only[nA,nS,nM,nK,vW,vL,vLm1,vK,vPrep,vTp1,vTp2,vDm,r0,rS]
 have hL1:1<=pL n:=by dsimp[pL];omega
 have hLm1:pLm1 n=pL n - 1:=rfl
 have htw:z64 n=(n+1)+z72 (pW n) (pLm1 n)+2*pL n*pK n+z71 (pW n) (pL n) (pK n):=rfl
 have h2LK:2*pL n*pK n=pL n*pK n+pL n*pK n:=by ring
 have hpl:z72 (pW n) (pLm1 n)=z81 (pW n)+z78 (pW n)+pLm1 n*z76 (pW n)+pW n:=rfl
 have htp1:z81 (pW n)=38*pW n+9+dmL (pW n)+gcdL (pW n):=rfl
 have htp2:z78 (pW n)=58*pW n+8:=rfl
 intro g hg
 rcases List.mem_append.mp hg with hg | hg
 . rcases List.mem_append.mp hg with hg | hg
   . exact q83 q98 (by simp[z84];omega) (by simp only[ubTrialPrep_len,r0,rS];omega) g hg
   . exact q82 hsB (by omega) (by omega) (by omega) (by rw[← hLm1];omega)
       (by omega) (by omega) (by omega) (by omega) (by omega) g hg
 . exact q83 z10 (by simp[z57];omega) (by simp only[ubTrialPost_len,r0,rS];omega) g hg
lemma q87 {w tB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ}
   (hsB:sB+z77 (pW n)<=w) (hz'sB:z'+pW n<=sB)
   (htB:tB+z64 n<=z') (hprev:pW n<=tB)
   (hz0:z0<tB) (hz1:z1<tB) (hzero:zeroBus+pW n<=tB)
   (hone:oneBus+pW n<=tB) (hkB:kBus+pW n<=tB) (hqB:qBus+pW n<=tB)
   (hX:X+pW n<=tB) :
   QValid w (z60.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]):=by
 dsimp only[z60,qSeq]
 intro g hg
 rcases List.mem_append.mp hg with hg | hg
 . rw[q81] at hg
   have htw:n+1<=z64 n:=by dsimp[z64];omega
   exact q80 (by simp only[nA,nK,r0,rS];omega) g hg
 . exact q56 hsB hz'sB htB hprev hz0 hz1 hzero hone hkB hqB hX g hg
lemma q24 {tB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ} {Act:ℕ->Prop}
   (hTr:∀ k,tB+(n+1)<=k->k<tB+z64 n->Act k)
   (hZ':∀ k,z'<=k->k<z'+pW n->Act k)
   (hS:∀ k,sB<=k->k<sB+z77 (pW n)->Act k) :
   ∀ g ∈ z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X],g.WritesTo Act:=by
 dsimp only[z19,qSeq,QBlock.comp]
 simp only[nA,nS,nM,nK,vW,vL,vLm1,vK,vPrep,vTp1,vTp2,vDm,r0,rS]
 have htw:z64 n=(n+1)+z72 (pW n) (pLm1 n)+2*pL n*pK n+z71 (pW n) (pL n) (pK n):=rfl
 have h2LK:2*pL n*pK n=pL n*pK n+pL n*pK n:=by ring
 have hpl:z72 (pW n) (pLm1 n)=z81 (pW n)+z78 (pW n)+pLm1 n*z76 (pW n)+pW n:=rfl
 intro g hg
 rcases List.mem_append.mp hg with hg | hg
 . rcases List.mem_append.mp hg with hg | hg
   . exact q51 q98 (fun k h1 h2=>by simp only[ubTrialPrep_len,r0,rS] at h2;exact hTr k (by omega) (by omega)) g hg
   . exact q54
       (fun k h1 h2=>hTr k (by omega) (by omega))
       (fun k h1 h2=>hTr k (by omega) (by omega))
       (fun k h1 h2=>hTr k (by omega) (by omega))
       hZ' hS g hg
 . exact q51 z10 (fun k h1 h2=>by simp only[ubTrialPost_len,r0,rS] at h2;exact hTr k (by omega) (by omega)) g hg
lemma q68 {tB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ} {Act:ℕ->Prop}
   (hTr:∀ k,tB<=k->k<tB+z64 n->Act k)
   (hZ':∀ k,z'<=k->k<z'+pW n->Act k)
   (hS:∀ k,sB<=k->k<sB+z77 (pW n)->Act k) :
   ∀ g ∈ z60.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X],g.WritesTo Act:=by
 dsimp only[z60,qSeq]
 intro g hg
 rcases List.mem_append.mp hg with hg | hg
 . rw[q81] at hg
   have htw:n+1<=z64 n:=by dsimp[z64];omega
   exact q58 (fun k h1 h2=>hTr k (by simp only[r0] at h1;omega)
     (by simp only[nA,nK,r0,rS] at h2;omega)) g hg
 . exact q24 (fun k h1 h2=>hTr k (by omega) h2) hZ' hS g hg
set_option maxHeartbeats 600000 in
lemma q11 {w tB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ}
   (hsB:sB+z77 (pW n)<=w) (hz'sB:z'+pW n<=sB)
   (htB:tB+z64 n<=z') (hprev:pW n<=tB)
   (hz0:z0<tB) (hz1:z1<tB) (hzero:zeroBus+pW n<=tB)
   (hone:oneBus+pW n<=tB) (hkB:kBus+pW n<=tB) (hqB:qBus+pW n<=tB)
   (hX:X+pW n<=tB)
   (hv:QValid w (z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]))
   (x1:Bits w)
   (hx0:x1 ⟨z0,by omega⟩=0) (hx1:x1 ⟨z1,by omega⟩=1)
   (hzeroB:readBus x1 zeroBus (pW n)=0) (honeB:readBus x1 oneBus (pW n)=1)
   (hkBV:readBus x1 kBus (pW n)=pK n) (hqBV:readBus x1 qBus (pW n)=2 ^ (pL n+1))
   (h2X:2*readBus x1 X (pW n)<=2 ^ pW n)
   (hclean:∀ q:Fin w,tB+(n+1)<=q.val->x1 q=0) :
   ∀ y:Bits w,runQ (toQGateList (z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]) hv) (ket x1) y≠0 ->
     (∀ q:Fin w,q.val<tB+(n+1)->y q=x1 q) /\
     (∀ q:Fin w,tB+z64 n<=q.val->y q=0) /\
     (readBus y (tB+z64 n - pW n) (pW n)=readBus x1 (tB - pW n) (pW n) \/
       (1<readBus y (tB+z64 n - pW n) (pW n) /\
        readBus y (tB+z64 n - pW n) (pW n)<readBus x1 X (pW n) /\
        readBus y (tB+z64 n - pW n) (pW n) ∣ readBus x1 X (pW n))) /\
     (0<readBus x1 (tB - pW n) (pW n)->0<readBus y (tB+z64 n - pW n) (pW n)):=by
 set W:=pW n;set L:=pL n;set Lm1:=pLm1 n;set K:=pK n
 set pPrep:=tB+(n+1)
 set pCos:=pPrep+z72 W Lm1
 set pSin:=pCos+L*K
 set pPost:=pSin+L*K
 set sqStart:=pPrep+z81 W+z78 W
 set zB:=pCos - W
 set aMod:=pPrep+W+dmL W
 set dirC:=pPrep+z81 W+53*W+8
 have hL1:1<=L:=by dsimp[L,pL];omega
 have hLm1:Lm1=L - 1:=rfl
 have htw:z64 n=(n+1)+z72 W Lm1+2*L*K+z71 W L K:=rfl
 have h2LK:2*L*K=L*K+L*K:=by ring
 have hpl:z72 W Lm1=z81 W+z78 W+Lm1*z76 W+W:=rfl
 have htp1:z81 W=38*W+9+dmL W+gcdL W:=rfl
 have htp2:z78 W=58*W+8:=rfl
 have hEnd:pPost+z71 W L K=tB+z64 n:=by dsimp[pPost,pSin,pCos,pPrep];omega
 have hP_prep:z84 [pPrep,n,z0,z1,W,Lm1,zeroBus,oneBus,tB,X]:=by
   simp[z84,pPrep];omega
 have hP_post:z57 [pPost,z0,z1,W,L,K,kBus,qBus,pCos,pSin,aMod,dirC,X,oneBus,tB - W]:=by
   simp[z57,pPost,pSin,pCos,pPrep,aMod,dirC];omega
 have hraw:z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X] =
     ((qUBlock q98).gates [pPrep,n,z0,z1,W,Lm1,zeroBus,oneBus,tB,X] ++
      z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) ++
     (qUBlock z10).gates [pPost,z0,z1,W,L,K,kBus,qBus,pCos,pSin,aMod,dirC,X,oneBus,tB - W]:=by
   dsimp only[z19,qSeq,QBlock.comp,pPrep,pCos,pSin,pPost,sqStart,zB,aMod,dirC,W,L,Lm1,K]
   simp only[nA,nS,nM,nK,vW,vL,vLm1,vK,vPrep,vTp1,vTp2,vDm,r0,rS]
 have hv1:=q83 q98 hP_prep (by simp only[ubTrialPrep_len,r0,rS];dsimp[pPrep];omega) (w:=w)
 have hv2:=q82 (w:=w) (sB:=sB) (z0:=z0) (z1:=z1) (W:=W) (L:=L) (K:=K)
   (sqStart:=sqStart) (zB:=zB) (z':=z') (X:=X) (pCos:=pCos) (pSin:=pSin)
   hsB (by omega) (by omega) (by dsimp[sqStart,pPrep];omega)
   (by dsimp[sqStart,pPrep];rw[← hLm1];omega) (by dsimp[zB,pCos,pPrep];omega)
   (by omega) (by omega) (by dsimp[pCos,pPrep];omega) (by dsimp[pSin,pCos,pPrep];omega)
 have hv3:=q83 z10 hP_post (by simp only[ubTrialPost_len,r0,rS];omega) (w:=w)
 rw[z67 hraw hv (hraw ▸ hv),z17 _ _ _ _ hv1 hv2 hv3,runQ_append,runQ_append]
 obtain⟨x2,hx2_run,hx2_out,hx2_sat⟩:=z12 q98 hP_prep
   (by simp only[ubTrialPrep_len,r0,rS];dsimp[pPrep];omega) hv1 x1
   (fun q h1 _=>hclean q (by dsimp[pPrep] at h1;omega))
 simp only[ubTrialPrep_len,r0,rS] at hx2_out
 rw[hx2_run]
 have hx2_lt:∀ q:Fin w,q.val<pPrep->x2 q=x1 q:=fun q hq=>hx2_out q (Or.inl hq)
 have hx2_bus:∀ a0,a0+W<=pPrep->readBus x2 a0 W=readBus x1 a0 W:=fun a0 ha0=>
   q85 (by omega) fun q _ h2=>hx2_lt q (by omega)
 have htp_sat:=q67 (b:=pPrep) (n:=n) (z0:=z0) (z1:=z1) (W:=W) (Lm1:=Lm1)
   (zeroBus:=zeroBus) (oneBus:=oneBus) (aRaw:=tB) (X:=X)
   (by rw[liftBits_lt x2 (by omega),hx2_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega)];exact hx0)
   (by rw[liftBits_lt x2 (by omega),hx2_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega)];exact hx1)
   (by dsimp[W,pW];omega)
   (by change readBus x2 zeroBus W=0;rw[hx2_bus zeroBus (by dsimp[pPrep];omega)];exact hzeroB)
   (by change readBus x2 oneBus W=1;rw[hx2_bus oneBus (by dsimp[pPrep];omega)];exact honeB)
   (by change 2*readBus x2 X W<=2 ^ W;rw[hx2_bus X (by dsimp[pPrep];omega)];exact h2X)
   hx2_sat.val
 set ψ2:=runQ (toQGateList (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) hv2) (ket x2)
 have hkit_clean:∀ u:Bits w,ψ2 u≠0 ->
     (∀ q:Fin w,q.val<zB->u q=x2 q)/\(∀ q:Fin w,pPost<=q.val->u q=0):=by
   intro u hu
   have h1:=q49 hsB hz'sB (by dsimp[zB,pCos,pPrep];omega)
     (by dsimp[zB,pCos,pPrep];omega) (by dsimp[zB,pCos,pPrep];omega)
     (by dsimp[sqStart,pPrep];omega) (by dsimp[sqStart,zB,pCos,pPrep];rw[← hLm1];omega)
     (by dsimp[zB,pCos,pPrep];omega) (by dsimp[pSin];omega)
     (by dsimp[pSin,pPost];omega) hv2 x2
     (by rw[hx2_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega)];exact hx0)
     (by rw[hx2_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega)];exact hx1)
     (by rw[hx2_bus X (by dsimp[pPrep];omega)];exact h2X)
     (fun j hj=>htp_sat.2.1 j (by omega))
     (fun q hq=>by rw[hx2_out q (Or.inr (by dsimp[pPrep];omega))];exact hclean q (by omega))
     u hu
   refine⟨h1.1,fun q hq=>?_⟩
   by_cases hqz:z'<=q.val
   . exact h1.2 q hqz
   . have hpre:=runQ_preserves_ctrl (fun p:Fin w=>pPost<=p.val/\p.val<z') _
       (fun qg hqg=>by
         have hwt:=q50 (fun k=>¬ (pPost<=k/\k<z')) _ _
           (q54
             (fun k h1 h2=>by dsimp[zB,pCos,pSin,pPost] at h1 h2 ⊢;omega)
             (fun k h1 h2=>by dsimp[pSin,pPost] at h1 h2 ⊢;omega)
             (fun k h1 h2=>by dsimp[pPost] at h1 h2 ⊢;omega)
             (fun k h1 _=>by omega)
             (fun k h1 _=>by omega)) qg hqg
         simpa only[not_not] using hwt) x2 u hu q ⟨hq,by omega⟩
     rw[← hpre,hx2_out q (Or.inr (by dsimp[pPost,pSin,pCos,pPrep] at hq ⊢;omega))]
     exact hclean q (by dsimp[pPost,pSin,pCos,pPrep] at hq ⊢;omega)
 intro y hy
 obtain⟨u,hu,hy_out,hy_sat⟩:=q94 z10 hP_post
   (by simp only[ubTrialPost_len,r0,rS];omega) hv3 ψ2
   (fun u hu q h1 _=>(hkit_clean u hu).2 q h1) y hy
 simp only[ubTrialPost_len,r0,rS] at hy_out
 have hy_lt:∀ q:Fin w,q.val<pPrep->y q=x1 q:=fun q hq=>by
   rw[hy_out q (Or.inl (by dsimp[pPost,pSin,pCos,pPrep] at hq ⊢;omega)),
       (hkit_clean u hu).1 q (by dsimp[zB,pCos,pPrep] at hq ⊢;omega),hx2_lt q hq]
 have hy_bus:∀ a0,a0+W<=pPrep->readBus y a0 W=readBus x1 a0 W:=fun a0 ha0=>
   q85 (by omega) fun q _ h2=>hy_lt q (by omega)
 have hps:=q64 (b:=pPost) (z0:=z0) (z1:=z1) (W:=W) (L:=L) (K:=K)
   (kBus:=kBus) (qBus:=qBus) (pCos:=pCos) (pSin:=pSin) (aMod:=aMod) (directCand:=dirC)
   (X:=X) (oneBus:=oneBus) (prevBestU:=tB - W)
   (by rw[liftBits_lt y (by omega),hy_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega)];exact hx0)
   (by rw[liftBits_lt y (by omega),hy_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega)];exact hx1)
   hL1 (by dsimp[L,W,pL,pW];omega) (z34 n)
   (by change readBus y kBus W=K;rw[hy_bus kBus (by dsimp[pPrep];omega)];exact hkBV)
   (by change readBus y qBus W=2 ^ (L+1);rw[hy_bus qBus (by dsimp[pPrep];omega)];exact hqBV)
   (z36 n)
   (by change readBus y oneBus W=1;rw[hy_bus oneBus (by dsimp[pPrep];omega)];exact honeB)
   (by change 2*readBus y X W<=2 ^ W;rw[hy_bus X (by dsimp[pPrep];omega)];exact h2X)
   hy_sat
 rw[hEnd] at hps
 change (readBus y (tB+z64 n - W) W=readBus y (tB - W) W \/
   (1<readBus y (tB+z64 n - W) W/\readBus y (tB+z64 n - W) W<readBus y X W /\
    readBus y (tB+z64 n - W) W ∣ readBus y X W)) /\
   (0<readBus y (tB - W) W->0<readBus y (tB+z64 n - W) W)/\_ at hps
 rw[hy_bus (tB - W) (by dsimp[pPrep];omega),hy_bus X (by dsimp[pPrep];omega)] at hps
 refine⟨hy_lt,fun q hq=>?_,hps.1,hps.2.1⟩
 rw[hy_out q (Or.inr (by omega))]
 exact (hkit_clean u hu).2 q (by omega)
lemma q37 {w tB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ}
   (hsB:sB+z77 (pW n)<=w) (hz'sB:z'+pW n<=sB)
   (htB:tB+z64 n<=z') (hprev:pW n<=tB)
   (hz0:z0<tB) (hz1:z1<tB) (hzero:zeroBus+pW n<=tB)
   (hone:oneBus+pW n<=tB) (hkB:kBus+pW n<=tB) (hqB:qBus+pW n<=tB)
   (hX:X+pW n<=tB)
   (hv:QValid w (z60.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]))
   (x0:Bits w)
   (hx0:x0 ⟨z0,by omega⟩=0) (hx1:x0 ⟨z1,by omega⟩=1)
   (hzeroB:readBus x0 zeroBus (pW n)=0) (honeB:readBus x0 oneBus (pW n)=1)
   (hkBV:readBus x0 kBus (pW n)=pK n) (hqBV:readBus x0 qBus (pW n)=2 ^ (pL n+1))
   (h2X:2*readBus x0 X (pW n)<=2 ^ pW n)
   (hclean:∀ q:Fin w,tB<=q.val->x0 q=0) :
   ∀ y:Bits w,runQ (toQGateList (z60.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]) hv) (ket x0) y≠0 ->
     (∀ q:Fin w,q.val<tB->y q=x0 q) /\
     (∀ q:Fin w,tB+z64 n<=q.val->y q=0) /\
     (readBus y (tB+z64 n - pW n) (pW n)=readBus x0 (tB - pW n) (pW n) \/
       (1<readBus y (tB+z64 n - pW n) (pW n) /\
        readBus y (tB+z64 n - pW n) (pW n)<readBus x0 X (pW n) /\
        readBus y (tB+z64 n - pW n) (pW n) ∣ readBus x0 X (pW n))) /\
     (0<readBus x0 (tB - pW n) (pW n)->0<readBus y (tB+z64 n - pW n) (pW n)):=by
 dsimp only[z60,qSeq] at hv ⊢
 rw[z22,runQ_append]
 intro y hy
 obtain⟨x1,hx1s,hxy⟩:=runQ_support _ _ y hy
 have htw:n+1<=z64 n:=by dsimp[z64];omega
 have hHpre:∀ q:Fin w,q.val<tB\/tB+(n+1)<=q.val->x1 q=x0 q:=fun q hq=>by
   have hpre:=runQ_preserves_ctrl (fun p:Fin w=>p.val<tB\/tB+(n+1)<=p.val) _
     (fun qg hqg=>q31 (fun p hp=>by omega)
       (q50 (fun k=>tB<=k/\k<tB+(n+1)) _ _
         (by rw[q81];exact q58 (fun k h1 h2=>by simp only[nA,nK,r0,rS] at h1 h2;omega)) qg hqg))
     x0 x1 hx1s q hq
   exact hpre.symm
 have hx1_bus:∀ a0,a0+pW n<=tB->readBus x1 a0 (pW n)=readBus x0 a0 (pW n):=fun a0 ha0=>
   q85 (by omega) fun q _ h2=>hHpre q (Or.inl (by omega))
 have hres:=q11 hsB hz'sB htB hprev hz0 hz1 hzero hone hkB hqB hX _ x1
   (by rw[hHpre ⟨z0,by omega⟩ (Or.inl hz0)];exact hx0)
   (by rw[hHpre ⟨z1,by omega⟩ (Or.inl hz1)];exact hx1)
   (by rw[hx1_bus zeroBus hzero];exact hzeroB)
   (by rw[hx1_bus oneBus hone];exact honeB)
   (by rw[hx1_bus kBus hkB];exact hkBV)
   (by rw[hx1_bus qBus hqB];exact hqBV)
   (by rw[hx1_bus X hX];exact h2X)
   (fun q hq=>by rw[hHpre q (Or.inr hq)];exact hclean q (by omega))
   y hxy
 rw[hx1_bus (tB - pW n) (by omega),hx1_bus X hX] at hres
 exact⟨fun q hq=>(hres.1 q (by omega)).trans (hHpre q (Or.inl hq)),hres.2.1,hres.2.2.1,hres.2.2.2⟩
set_option maxHeartbeats 1200000 in
lemma q76 {w tB n z0 z1 sB z' zeroBus oneBus kBus qBus X A B:ℕ}
   (hsB:sB+z77 (pW n)<=w) (hz'sB:z'+pW n<=sB)
   (htB:tB+z64 n<=z') (hprev:pW n<=tB)
   (hz0:z0<tB) (hz1:z1<tB) (hzero:zeroBus+pW n<=tB)
   (hone:oneBus+pW n<=tB) (hkB:kBus+pW n<=tB) (hqB:qBus+pW n<=tB)
   (hX:X+pW n<=tB)
   (hv:QValid w (z60.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]))
   (x0:Bits w)
   (hx0:x0 ⟨z0,by omega⟩=0) (hx1:x0 ⟨z1,by omega⟩=1)
   (hzeroB:readBus x0 zeroBus (pW n)=0) (honeB:readBus x0 oneBus (pW n)=1)
   (hkBV:readBus x0 kBus (pW n)=pK n) (hqBV:readBus x0 qBus (pW n)=2 ^ (pL n+1))
   (hclean:∀ q:Fin w,tB<=q.val->x0 q=0)
   (hXlt:readBus x0 X (pW n)<2 ^ n) (hXodd:readBus x0 X (pW n) % 2=1)
   (hA:1<A) (hB:1<B) (hAB_cop:Nat.gcd A B=1) (hAB_eq:A*B=readBus x0 X (pW n)) :
   (1:ℝ) / (8*((n:ℝ)+1)) <=
     probEvent (fun y=>0<readBus y (tB+z64 n - pW n) (pW n))
       (runQ (toQGateList (z60.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]) hv) (ket x0)):=by
 set W:=pW n;set L:=pL n;set Lm1:=pLm1 n;set K:=pK n
 set Xv:=readBus x0 X W
 have hX3:3<=Xv:=by dsimp[Xv];nlinarith
 have h2X:2*Xv<=2 ^ W:=by
   have:2 ^ (n+1)<=2 ^ W:=Nat.pow_le_pow_right (by decide) (by dsimp[W,pW];omega)
   rw[pow_succ'] at this;omega
 have htw:z64 n=(n+1)+z72 W Lm1+2*L*K+z71 W L K:=rfl
 have h2LK:2*L*K=L*K+L*K:=by ring
 have hpl:z72 W Lm1=z81 W+z78 W+Lm1*z76 W+W:=rfl
 have htp1:z81 W=38*W+9+dmL W+gcdL W:=rfl
 have htp2:z78 W=58*W+8:=rfl
 have hL1:1<=L:=by dsimp[L,pL];omega
 have hLm1:Lm1=L - 1:=rfl
 set pPrep:=tB+(n+1)
 set pCos:=pPrep+z72 W Lm1
 set pSin:=pCos+L*K
 set pPost:=pSin+L*K
 set sqStart:=pPrep+z81 W+z78 W
 set zB:=pCos - W
 set aMod:=pPrep+W+dmL W
 set dirC:=pPrep+z81 W+53*W+8
 have hEnd:pPost+z71 W L K=tB+z64 n:=by dsimp[pPost,pSin,pCos,pPrep];omega
 dsimp only[z60,qSeq] at hv ⊢
 rw[z22]
 have hHraw:(z47 v0 (v1+1)).gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X] =
     (List.range (n+1)).map (fun i=>RawQGate.H (tB+i)):=by
   rw[q81];rfl
 have hvH:QValid w ((List.range (n+1)).map (fun i=>RawQGate.H (tB+i))):=q80 (by omega)
 rw[z67 hHraw _ hvH]
 set gsR:=toQGateList (z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X])
   (fun g hg=>hv g (List.mem_append_right _ hg))
 let Act:Fin w->Prop:=fun q=>(pPrep<=q.val/\q.val<tB+z64 n)\/(z'<=q.val/\q.val<sB+z77 W)
 have hAct:∀ g ∈ gsR,PreservesCtrl (fun q=>¬ Act q) g:=
   q50 (fun k=>(pPrep<=k/\k<tB+z64 n)\/(z'<=k/\k<sB+z77 W)) _ _
     (q24 (fun k h1 h2=>Or.inl ⟨h1,h2⟩) (fun k h1 h2=>Or.inr ⟨h1,by omega⟩)
       (fun k h1 h2=>Or.inr ⟨by omega,h2⟩))
 rw[q9 (by omega) hvH gsR Act hAct
   (fun i hi hc=>by dsimp[Act,pPrep] at hc;omega) x0
   (fun i hi=>hclean ⟨tB+i,by omega⟩ (by dsimp;omega))
   (fun q hq=>hclean q (by dsimp[Act,pPrep] at hq;omega))]
 let succProb:ℕ->ℝ:=fun r=>
   if 1<Nat.gcd r Xv/\Nat.gcd r Xv<Xv then 1
   else if Phase2.HasGoodOrder Xv r then (7:ℝ) / (8*((n:ℝ)+1)) else 0
 have hkit_ge:=Phase2.kitaev_trial_success_ge hXlt hXodd hA hB hAB_cop hAB_eq succProb
   (fun r=>by dsimp[succProb];split_ifs <;> positivity)
   (fun r hr=>by simp[succProb,hr])
   (fun r hr=>by
     have hcop:Nat.gcd r Xv=1:=hr.1
     dsimp[succProb];rw[ite_eq_right (by omega),ite_eq_left hr])
 refine le_trans hkit_ge (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha=>?_) (by positivity))
 set x1:=writeNat tB (n+1) a x0
 have hx1_lt:∀ q:Fin w,q.val<tB->x1 q=x0 q:=fun q hq=>z62 x0 q (Or.inl hq)
 have hx1_clean:∀ q:Fin w,pPrep<=q.val->x1 q=0:=fun q hq=>by
   dsimp only[x1];rw[z62 x0 q (Or.inr hq)];exact hclean q (by dsimp[pPrep] at hq;omega)
 have hx1_bus:∀ a0,a0+W<=tB->readBus x1 a0 W=readBus x0 a0 W:=fun a0 ha0=>
   q85 (by omega) fun q _ h2=>hx1_lt q (by omega)
 have hx1_a:readNat (liftBits x1) tB (n+1)=a:=by
   change readBus x1 tB (n+1)=a
   rw[readBus_writeNat (by omega),Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
 have hP_prep:z84 [pPrep,n,z0,z1,W,Lm1,zeroBus,oneBus,tB,X]:=by simp[z84,pPrep];omega
 have hP_post:z57 [pPost,z0,z1,W,L,K,kBus,qBus,pCos,pSin,aMod,dirC,X,oneBus,tB - W]:=by
   simp[z57,pPost,pSin,pCos,pPrep,aMod,dirC];omega
 have hv1:=q83 q98 hP_prep (by simp only[ubTrialPrep_len,r0,rS];dsimp[pPrep];omega) (w:=w)
 have hv2:=q82 (w:=w) (sB:=sB) (z0:=z0) (z1:=z1) (W:=W) (L:=L) (K:=K)
   (sqStart:=sqStart) (zB:=zB) (z':=z') (X:=X) (pCos:=pCos) (pSin:=pSin)
   hsB (by omega) (by omega) (by dsimp[sqStart,pPrep];omega)
   (by dsimp[sqStart,pPrep];rw[← hLm1];omega) (by dsimp[zB,pCos,pPrep];omega)
   (by omega) (by omega) (by dsimp[pCos,pPrep];omega) (by dsimp[pSin,pCos,pPrep];omega)
 have hv3:=q83 z10 hP_post (by simp only[ubTrialPost_len,r0,rS];omega) (w:=w)
 have hgsR_eq:runQ gsR (ket x1) =
     runQ (toQGateList ((qUBlock z10).gates [pPost,z0,z1,W,L,K,kBus,qBus,pCos,pSin,aMod,dirC,X,oneBus,tB - W]) hv3)
       (runQ (toQGateList (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) hv2)
         (runQ (toQGateList ((qUBlock q98).gates [pPrep,n,z0,z1,W,Lm1,zeroBus,oneBus,tB,X]) hv1) (ket x1))):=by
   have hraw:z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X] =
       ((qUBlock q98).gates [pPrep,n,z0,z1,W,Lm1,zeroBus,oneBus,tB,X] ++
        z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) ++
       (qUBlock z10).gates [pPost,z0,z1,W,L,K,kBus,qBus,pCos,pSin,aMod,dirC,X,oneBus,tB - W]:=by
     dsimp only[z19,qSeq,QBlock.comp,pPrep,pCos,pSin,pPost,sqStart,zB,aMod,dirC,W,L,Lm1,K]
     simp only[nA,nS,nM,nK,vW,vL,vLm1,vK,vPrep,vTp1,vTp2,vDm,r0,rS]
   have hvR:=(fun g hg=>hv g (List.mem_append_right _ hg):QValid w (z19.gates [tB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]))
   change runQ (toQGateList _ hvR) (ket x1)=_
   rw[z67 hraw hvR (hraw ▸ hvR),z17 _ _ _ _ hv1 hv2 hv3,runQ_append,runQ_append]
 rw[hgsR_eq]
 obtain⟨x2,hx2_run,hx2_out,hx2_sat⟩:=z12 q98 hP_prep
   (by simp only[ubTrialPrep_len,r0,rS];omega) hv1 x1 (fun q h1 _=>hx1_clean q h1)
 simp only[ubTrialPrep_len,r0,rS] at hx2_out
 rw[hx2_run]
 have hx2_lt:∀ q:Fin w,q.val<pPrep->x2 q=x1 q:=fun q hq=>hx2_out q (Or.inl hq)
 have hx2_bus:∀ a0,a0+W<=tB->readBus x2 a0 W=readBus x0 a0 W:=fun a0 ha0=>
   (q85 (by omega) fun q _ h2=>hx2_lt q (by dsimp[pPrep];omega)).trans (hx1_bus a0 ha0)
 have htp:=q67 (b:=pPrep) (n:=n) (z0:=z0) (z1:=z1) (W:=W) (Lm1:=Lm1)
   (zeroBus:=zeroBus) (oneBus:=oneBus) (aRaw:=tB) (X:=X)
   (by rw[liftBits_lt x2 (by omega),hx2_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z0,by omega⟩ hz0];exact hx0)
   (by rw[liftBits_lt x2 (by omega),hx2_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z1,by omega⟩ hz1];exact hx1)
   (by dsimp[W,pW];omega)
   (by change readBus x2 zeroBus W=0;rw[hx2_bus zeroBus hzero];exact hzeroB)
   (by change readBus x2 oneBus W=1;rw[hx2_bus oneBus hone];exact honeB)
   (by change 2*readBus x2 X W<=2 ^ W;rw[hx2_bus X hX];exact h2X)
   hx2_sat.val
 have hx2_a:readNat (liftBits x2) tB (n+1)=a:=by
   rw[← hx1_a];exact readNat_congr fun i hi=>by
     rw[liftBits_lt x2 (by omega),liftBits_lt x1 (by omega)];exact hx2_lt ⟨tB+i,by omega⟩ (by dsimp[pPrep];omega)
 have htp_gt1:=htp.2.2 (by change 1<readBus x2 X W;rw[hx2_bus X hX];omega)
 rw[hx2_a,show V (liftBits x2) W X=Xv from hx2_bus X hX] at htp_gt1
 set ψ2:=runQ (toQGateList (z40.gates [sB,z0,z1,W,L,K,sqStart,zB,z',X,pCos,pSin]) hv2) (ket x2)
 have hkit_clean:∀ u:Bits w,ψ2 u≠0 ->
     (∀ q:Fin w,q.val<zB->u q=x2 q)/\(∀ q:Fin w,pPost<=q.val->u q=0):=by
   intro u hu
   have h1:=q49 hsB hz'sB (by omega) (by omega) (by omega) (by omega) (by rw[← hLm1];omega)
     (by omega) (by omega) (by omega) hv2 x2
     (by rw[hx2_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z0,by omega⟩ hz0];exact hx0)
     (by rw[hx2_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z1,by omega⟩ hz1];exact hx1)
     (by rw[hx2_bus X hX];exact h2X)
     (fun j hj=>htp.2.1 j (by omega))
     (fun q hq=>by rw[hx2_out q (Or.inr (by dsimp[pPrep];omega))];exact hx1_clean q (by dsimp[pPrep];omega))
     u hu
   refine⟨h1.1,fun q hq=>?_⟩
   by_cases hqz:z'<=q.val
   . exact h1.2 q hqz
   . have hpre:=runQ_preserves_ctrl (fun p:Fin w=>pPost<=p.val/\p.val<z') _
       (fun qg hqg=>by
         have hwt:=q50 (fun k=>¬ (pPost<=k/\k<z')) _ _
           (q54
             (fun k h1 h2=>by dsimp[zB,pCos,pSin,pPost] at h1 h2 ⊢;omega)
             (fun k h1 h2=>by dsimp[pSin,pPost] at h1 h2 ⊢;omega)
             (fun k h1 h2=>by dsimp[pPost] at h1 h2 ⊢;omega)
             (fun k h1 _=>by omega) (fun k h1 _=>by omega)) qg hqg
         simpa only[not_not] using hwt) x2 u hu q ⟨hq,by omega⟩
     rw[← hpre,hx2_out q (Or.inr (by dsimp[pPost,pSin,pCos] at hq ⊢;omega))]
     exact hx1_clean q (by dsimp[pPost,pSin,pCos] at hq ⊢;omega)
 dsimp only[succProb]
 split_ifs with hdir hgood
 ·
   rw[← runQ_append]
   rw[q6]
   intro y hy
   rw[runQ_append] at hy
   obtain⟨u,hu,hy_out,hy_sat⟩:=q94 z10 hP_post
     (by simp only[ubTrialPost_len,r0,rS];omega) hv3 ψ2
     (fun u hu q h1 _=>(hkit_clean u hu).2 q h1) y hy
   simp only[ubTrialPost_len,r0,rS] at hy_out
   have hy_zB:∀ q:Fin w,q.val<zB->y q=x2 q:=fun q hq=>
     (hy_out q (Or.inl (by dsimp[pPost,pSin,pCos,zB] at hq ⊢;omega))).trans ((hkit_clean u hu).1 q hq)
   have hy_busZ:∀ a0,a0+W<=zB->readBus y a0 W=readBus x2 a0 W:=fun a0 ha0=>
     q85 (by omega) fun q _ h2=>hy_zB q (by omega)
   have hps:=(q64 (b:=pPost) (z0:=z0) (z1:=z1) (W:=W) (L:=L) (K:=K)
     (kBus:=kBus) (qBus:=qBus) (pCos:=pCos) (pSin:=pSin) (aMod:=aMod) (directCand:=dirC)
     (X:=X) (oneBus:=oneBus) (prevBestU:=tB - W)
     (by rw[liftBits_lt y (by omega),hy_zB ⟨z0,by omega⟩ (by dsimp[zB,pCos,pPrep];omega),hx2_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z0,by omega⟩ hz0];exact hx0)
     (by rw[liftBits_lt y (by omega),hy_zB ⟨z1,by omega⟩ (by dsimp[zB,pCos,pPrep];omega),hx2_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z1,by omega⟩ hz1];exact hx1)
     hL1 (by dsimp[L,W,pL,pW];omega) (z34 n)
     (by change readBus y kBus W=K;rw[hy_busZ kBus (by dsimp[zB,pCos,pPrep];omega),hx2_bus kBus hkB];exact hkBV)
     (by change readBus y qBus W=2 ^ (L+1);rw[hy_busZ qBus (by dsimp[zB,pCos,pPrep];omega),hx2_bus qBus hqB];exact hqBV)
     (z36 n)
     (by change readBus y oneBus W=1;rw[hy_busZ oneBus (by dsimp[zB,pCos,pPrep];omega),hx2_bus oneBus hone];exact honeB)
     (by change 2*readBus y X W<=2 ^ W;rw[hy_busZ X (by dsimp[zB,pCos,pPrep];omega),hx2_bus X hX];exact h2X)
     hy_sat).2.2 (by change 1<readBus y X W;rw[hy_busZ X (by dsimp[zB,pCos,pPrep];omega),hx2_bus X hX];omega)
   dsimp only at hps
   have hdirY:V (liftBits y) W dirC=Nat.gcd (a % Xv) Xv:=by
     change readBus y dirC W=_
     rw[hy_busZ dirC (by dsimp[dirC,zB,pCos,pPrep];omega)]
     have h1:=htp_gt1.2.1;rw[ite_eq_left hdir] at h1;exact h1
   rw[hEnd,hdirY,show V (liftBits y) W X=Xv from (hy_busZ X (by dsimp[zB,pCos,pPrep];omega)).trans (hx2_bus X hX)] at hps
   rw[ite_eq_left hdir.1] at hps
   exact (hps ⟨hdir.1,hdir.2,Nat.gcd_dvd_right _ _⟩).2
 ·
   have hPostFit:pPost+z10.len [pPost,z0,z1,W,L,K,kBus,qBus,pCos,pSin,aMod,dirC,X,oneBus,tB - W]<=w:=by
     simp only[ubTrialPost_len,r0,rS];omega
   have hkp:=q16 (w:=w) (n:=n) (W:=W) (L:=L) (K:=K) rfl rfl rfl
     hsB hz'sB (by omega) (by omega) (by omega) (by omega) (by rw[← hLm1];omega)
     (by omega) (by omega) (by omega) hv2 x2
     (by rw[hx2_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z0,by omega⟩ hz0];exact hx0)
     (by rw[hx2_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z1,by omega⟩ hz1];exact hx1)
     (by change V (liftBits x2) W zB=1;exact htp.1)
     (fun q hq=>by rw[hx2_out q (Or.inr (by dsimp[zB,pCos] at hq ⊢;omega))];exact hx1_clean q (by omega))
     (a % Xv) (by rw[hx2_bus X hX];exact hXlt) (by rw[hx2_bus X hX];exact hX3)
     (by rw[hx2_bus X hX];exact hgood)
     (fun j hj=>htp.2.1 j (by omega))
     (fun j hj=>by
       have:=htp_gt1.2.2 hgood.1 j (by omega)
       rw[hx2_bus X hX];exact this)
   rw[hx2_bus X hX] at hkp
   refine le_trans hkp (q40 z10 hP_post hPostFit hv3 ψ2 _ _
     (fun u hu q h1 _=>(hkit_clean u hu).2 q h1) fun u y hu hhit hy_out hy_sat=>?_)
   simp only[ubTrialPost_len,r0,rS] at hy_out
   have hy_zB:∀ q:Fin w,q.val<zB->y q=x2 q:=fun q hq=>
     (hy_out q (Or.inl (by dsimp[pPost,pSin,pCos,zB] at hq ⊢;omega))).trans ((hkit_clean u hu).1 q hq)
   have hy_busZ:∀ a0,a0+W<=zB->readBus y a0 W=readBus x2 a0 W:=fun a0 ha0=>
     q85 (by omega) fun q _ h2=>hy_zB q (by omega)
   have hps:=(q64 (b:=pPost) (z0:=z0) (z1:=z1) (W:=W) (L:=L) (K:=K)
     (kBus:=kBus) (qBus:=qBus) (pCos:=pCos) (pSin:=pSin) (aMod:=aMod) (directCand:=dirC)
     (X:=X) (oneBus:=oneBus) (prevBestU:=tB - W)
     (by rw[liftBits_lt y (by omega),hy_zB ⟨z0,by omega⟩ (by dsimp[zB,pCos,pPrep];omega),hx2_lt ⟨z0,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z0,by omega⟩ hz0];exact hx0)
     (by rw[liftBits_lt y (by omega),hy_zB ⟨z1,by omega⟩ (by dsimp[zB,pCos,pPrep];omega),hx2_lt ⟨z1,by omega⟩ (by dsimp[pPrep];omega),hx1_lt ⟨z1,by omega⟩ hz1];exact hx1)
     hL1 (by dsimp[L,W,pL,pW];omega) (z34 n)
     (by change readBus y kBus W=K;rw[hy_busZ kBus (by dsimp[zB,pCos,pPrep];omega),hx2_bus kBus hkB];exact hkBV)
     (by change readBus y qBus W=2 ^ (L+1);rw[hy_busZ qBus (by dsimp[zB,pCos,pPrep];omega),hx2_bus qBus hqB];exact hqBV)
     (z36 n)
     (by change readBus y oneBus W=1;rw[hy_busZ oneBus (by dsimp[zB,pCos,pPrep];omega),hx2_bus oneBus hone];exact honeB)
     (by change 2*readBus y X W<=2 ^ W;rw[hy_busZ X (by dsimp[zB,pCos,pPrep];omega),hx2_bus X hX];exact h2X)
     hy_sat).2.2 (by change 1<readBus y X W;rw[hy_busZ X (by dsimp[zB,pCos,pPrep];omega),hx2_bus X hX];omega)
   dsimp only at hps
   have hdirY:V (liftBits y) W dirC=0:=by
     change readBus y dirC W=0
     rw[hy_busZ dirC (by dsimp[dirC,zB,pCos,pPrep];omega)]
     have h1:=htp_gt1.2.1;rw[ite_eq_right hdir] at h1;exact h1
   have haMY:V (liftBits y) W aMod=a % Xv:=by
     change readBus y aMod W=_
     rw[hy_busZ aMod (by dsimp[aMod,zB,pCos,pPrep];omega)]
     exact htp_gt1.1
   have hdecY:Phase2.kitaevDecode L
       (fun j=>∑ k:Fin K,if liftBits y (pCos+j.val*K+k.val)=0 then 1 else 0)
       (fun j=>∑ k:Fin K,if liftBits y (pSin+j.val*K+k.val)=0 then 1 else 0) K =
       z43 L K pCos pSin u:=by
     dsimp only[z43]
     have hC:∀ j:Fin L,∀ k:Fin K,liftBits y (pCos+j.val*K+k.val)=liftBits u (pCos+j.val*K+k.val):=fun j k=>by
       have hlt:j.val*K+k.val<L*K:=by
         have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega
       rw[liftBits_lt y (by omega),liftBits_lt u (by omega)]
       exact hy_out ⟨pCos+j.val*K+k.val,by omega⟩ (Or.inl (by dsimp[pPost,pSin];omega))
     have hS:∀ j:Fin L,∀ k:Fin K,liftBits y (pSin+j.val*K+k.val)=liftBits u (pSin+j.val*K+k.val):=fun j k=>by
       have hlt:j.val*K+k.val<L*K:=by
         have:=Nat.mul_le_mul_right K (show j.val+1<=L by omega);rw[add_mul,one_mul] at this;omega
       rw[liftBits_lt y (by omega),liftBits_lt u (by omega)]
       exact hy_out ⟨pSin+j.val*K+k.val,by omega⟩ (Or.inl (by dsimp[pPost];omega))
     simp only[hC,hS]
   rw[hEnd,hdirY,haMY,hdecY,show V (liftBits y) W X=Xv from (hy_busZ X (by dsimp[zB,pCos,pPrep];omega)).trans (hx2_bus X hX)] at hps
   simp only[Nat.not_lt_zero,↓reduceIte] at hps
   exact (hps hhit).2
 . exact z24 _ _
def z27:QBlock:=
 let arg:=a11 (lf v0+eW (lf v1)+v0*z52 (lf v1))
   (lf v1) (lf v2) (lf v3) (lf v4) (lf v5) (lf v6) (lf v7) (lf v8) (lf v9) (lf v10)
 qIter (eR v1).val (z49 v1).val (eR v1).ok (z49 v1).ok (z60.comp arg.fn arg.ok)
   (fun v _ _=>by dsimp only[QBlock.comp];rw[qTrial_len];rfl)
@[simp] lemma qRTrials_len (v:Env):z27.len v=pR (R 1 v)*z53 (R 1 v):=rfl
lemma q78 {w qB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ}
   (hsB:sB+z77 (pW n)<=w) (hz'sB:z'+pW n<=sB)
   (hqB':qB+pW n+pR n*z64 n<=z')
   (hz0:z0<qB) (hz1:z1<qB) (hzero:zeroBus+pW n<=qB)
   (hone:oneBus+pW n<=qB) (hkB:kBus+pW n<=qB) (hqB:qBus+pW n<=qB)
   (hX:X+pW n<=qB) :
   QValid w (z27.gates [qB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]):=by
 intro g hg
 simp only[z27,qIter,QBlock.comp,List.mem_flatMap,List.mem_range,
   nA,nM,vR,vW,vTrialW,r0,rS,List.tail_cons] at hg
 obtain⟨t,ht,hgt⟩:=hg
 have htm:(t+1)*z64 n<=pR n*z64 n:=Nat.mul_le_mul_right _ (by omega)
 rw[add_mul,one_mul] at htm
 exact q87 hsB hz'sB (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega) g hgt
lemma q44 {qB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ} {Act:ℕ->Prop}
   (hTr:∀ k,qB+pW n<=k->k<qB+pW n+pR n*z64 n->Act k)
   (hZ':∀ k,z'<=k->k<z'+pW n->Act k)
   (hS:∀ k,sB<=k->k<sB+z77 (pW n)->Act k) :
   ∀ g ∈ z27.gates [qB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X],g.WritesTo Act:=by
 intro g hg
 simp only[z27,qIter,QBlock.comp,List.mem_flatMap,List.mem_range,
   nA,nM,vR,vW,vTrialW,r0,rS,List.tail_cons] at hg
 obtain⟨t,ht,hgt⟩:=hg
 have htm:(t+1)*z64 n<=pR n*z64 n:=Nat.mul_le_mul_right _ (by omega)
 rw[add_mul,one_mul] at htm
 exact q68 (fun k h1 h2=>hTr k (by omega) (by omega)) hZ' hS g hgt
lemma q7 {w qB n z0 z1 sB z' zeroBus oneBus kBus qBus X:ℕ}
   (hsB:sB+z77 (pW n)<=w) (hz'sB:z'+pW n<=sB)
   (hqB':qB+pW n+pR n*z64 n<=z')
   (hz0:z0<qB) (hz1:z1<qB) (hzero:zeroBus+pW n<=qB)
   (hone:oneBus+pW n<=qB) (hkB:kBus+pW n<=qB) (hqB:qBus+pW n<=qB)
   (hX:X+pW n<=qB)
   (hv:QValid w (z27.gates [qB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]))
   (x0:Bits w)
   (hx0:x0 ⟨z0,by omega⟩=0) (hx1:x0 ⟨z1,by omega⟩=1)
   (hzeroB:readBus x0 zeroBus (pW n)=0) (honeB:readBus x0 oneBus (pW n)=1)
   (hkBV:readBus x0 kBus (pW n)=pK n) (hqBV:readBus x0 qBus (pW n)=2 ^ (pL n+1))
   (h2X:2*readBus x0 X (pW n)<=2 ^ pW n)
   (hu0:readBus x0 qB (pW n)=0)
   (hclean:∀ q:Fin w,qB+pW n<=q.val->x0 q=0) :
   let ψ:=runQ (toQGateList (z27.gates [qB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]) hv) (ket x0)
   (∀ y:Bits w,ψ y≠0 ->
     (∀ q:Fin w,q.val<qB+pW n->y q=x0 q) /\
     (∀ q:Fin w,qB+pW n+pR n*z64 n<=q.val->y q=0) /\
     (readBus y (qB+pR n*z64 n) (pW n)=0 \/
       (1<readBus y (qB+pR n*z64 n) (pW n) /\
        readBus y (qB+pR n*z64 n) (pW n)<readBus x0 X (pW n) /\
        readBus y (qB+pR n*z64 n) (pW n) ∣ readBus x0 X (pW n)))) /\
   (readBus x0 X (pW n)<2 ^ n->readBus x0 X (pW n) % 2=1 ->
     (∃ A B,1<A/\1<B/\Nat.gcd A B=1/\A*B=readBus x0 X (pW n)) ->
     probEvent (fun y=>readBus y (qB+pR n*z64 n) (pW n)=0) ψ <=
       1 / (4*((2*n+2:ℕ):ℝ))):=by
 let stepRaw:ℕ->List RawQGate:=fun t=>
   z60.gates [qB+pW n+t*z64 n,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]
 let prefRaw:ℕ->List RawQGate:=fun m=>(List.range m).flatMap stepRaw
 have hStepV:∀ t<pR n,QValid w (stepRaw t):=fun t ht=>by
   have htm:(t+1)*z64 n<=pR n*z64 n:=Nat.mul_le_mul_right _ (by omega)
   rw[add_mul,one_mul] at htm
   exact q87 hsB hz'sB (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega) (by omega) (by omega)
 have hPrefV:∀ m ≤ pR n,QValid w (prefRaw m):=fun m hm g hg=>by
   obtain⟨t,ht,hgt⟩:=List.mem_flatMap.mp hg
   exact hStepV t (by have:=List.mem_range.mp ht;omega) g hgt
 have hInd:∀ m (hm:m<=pR n),
     let ψm:=runQ (toQGateList (prefRaw m) (hPrefV m hm)) (ket x0)
     (∀ y:Bits w,ψm y≠0 ->
       (∀ q:Fin w,q.val<qB+pW n->y q=x0 q) /\
       (∀ q:Fin w,qB+pW n+m*z64 n<=q.val->y q=0) /\
       (readBus y (qB+m*z64 n) (pW n)=0 \/
         (1<readBus y (qB+m*z64 n) (pW n) /\
          readBus y (qB+m*z64 n) (pW n)<readBus x0 X (pW n) /\
          readBus y (qB+m*z64 n) (pW n) ∣ readBus x0 X (pW n)))) /\
     (readBus x0 X (pW n)<2 ^ n->readBus x0 X (pW n) % 2=1 ->
       (∃ A B,1<A/\1<B/\Nat.gcd A B=1/\A*B=readBus x0 X (pW n)) ->
       probEvent (fun y=>readBus y (qB+m*z64 n) (pW n)=0) ψm <=
         (1 - 1 / (8*((n:ℝ)+1))) ^ m):=by
   intro m
   induction m with
   | zero=>
     intro _
     simp only[prefRaw,List.range_zero,List.flatMap_nil,toQGateList,runQ_nil,zero_mul,add_zero,pow_zero]
     refine⟨fun y hy=>?_,fun _ _ _=>?_⟩
     . have heq:y=x0:=by by_contra hne;simp[ket,hne] at hy
       subst heq;exact⟨fun _ _=>rfl,hclean,Or.inl hu0⟩
     . rw[pe_ket,ite_eq_left hu0]
   | succ m ih=>
     intro hm
     have ⟨hSupp,hFail⟩:=ih (by omega)
     have heq:prefRaw (m+1)=prefRaw m ++ stepRaw m:=by
       simp[prefRaw,List.range_succ]
     have hv':QValid w (prefRaw m ++ stepRaw m):=heq ▸ hPrefV (m+1) hm
     dsimp only
     rw[z67 heq _ hv',z22,runQ_append,
         z31 (prefRaw m) _ (hPrefV m (by omega)),
         z31 (stepRaw m) _ (hStepV m (by omega))]
     set ψm:=runQ (toQGateList (prefRaw m) (hPrefV m (by omega))) (ket x0)
     set tB:=qB+pW n+m*z64 n
     have htm:(m+1)*z64 n<=pR n*z64 n:=Nat.mul_le_mul_right _ hm
     rw[add_mul,one_mul] at htm
     have htEnd:tB+z64 n=qB+pW n+(m+1)*z64 n:=by dsimp[tB];rw[add_mul,one_mul];omega
     have hUpos:tB+z64 n - pW n=qB+(m+1)*z64 n:=by omega
     have hPpos:tB - pW n=qB+m*z64 n:=by dsimp[tB];omega
     have hStepClean:∀ x:Bits w,ψm x≠0 ->
         x ⟨z0,by omega⟩=0/\x ⟨z1,by omega⟩=1 /\
         readBus x zeroBus (pW n)=0/\readBus x oneBus (pW n)=1 /\
         readBus x kBus (pW n)=pK n/\readBus x qBus (pW n)=2 ^ (pL n+1) /\
         readBus x X (pW n)=readBus x0 X (pW n) /\
         (∀ q:Fin w,tB<=q.val->x q=0):=fun x hx=>by
       have ⟨h1,h2,_⟩:=hSupp x hx
       have hB:∀ a0,a0+pW n<=qB->readBus x a0 (pW n)=readBus x0 a0 (pW n):=fun a0 ha0=>
         q85 (by omega) fun q _ hq2=>h1 q (by omega)
       exact⟨by rw[h1 ⟨z0,by omega⟩ (by dsimp;omega)];exact hx0,
              by rw[h1 ⟨z1,by omega⟩ (by dsimp;omega)];exact hx1,
              by rw[hB zeroBus hzero];exact hzeroB,
              by rw[hB oneBus hone];exact honeB,
              by rw[hB kBus hkB];exact hkBV,
              by rw[hB qBus hqB];exact hqBV,
              hB X hX,h2⟩
     refine⟨fun y hy=>?_,fun hXlt hXodd ⟨A,B,hA,hB,hABc,hABe⟩=>?_⟩
     . obtain⟨x,hx,hxy⟩:=runQ_support _ ψm y hy
       have ⟨h1,h2,h3⟩:=hSupp x hx
       have ⟨cz0,cz1,c0,c1,ck,cq,cX,ccl⟩:=hStepClean x hx
       have hsc:=q37 hsB hz'sB (by omega) (by omega) (by omega) (by omega)
         (by omega) (by omega) (by omega) (by omega) (by omega) (hStepV m (by omega)) x
         cz0 cz1 c0 c1 ck cq (by rw[cX];exact h2X) ccl y hxy
       rw[hUpos,htEnd,hPpos,cX] at hsc
       refine⟨fun q hq=>(hsc.1 q (by omega)).trans (h1 q hq),hsc.2.1,?_⟩
       rcases hsc.2.2.1 with heqU | hfac
       . rw[heqU];exact h3
       . exact Or.inr hfac
     . let Act:Fin w->Prop:=fun q=>(tB<=q.val/\q.val<tB+z64 n)\/(z'<=q.val/\q.val<sB+z77 (pW n))
       have hCleanAct:CleanAct Act (toQGateList (stepRaw m) (hStepV m (by omega))) ψm:=
         ⟨q50 (fun k=>(tB<=k/\k<tB+z64 n)\/(z'<=k/\k<sB+z77 (pW n))) _ _
             (q68 (fun k h1 h2=>Or.inl ⟨h1,h2⟩) (fun k h1 h2=>Or.inr ⟨h1,by omega⟩)
               (fun k h1 h2=>Or.inr ⟨by omega,h2⟩)),
          fun x hx q hq=>(hSupp x hx).2.1 q (by dsimp[Act] at hq;omega)⟩
       have hle:=bd_prob_le (fun y=>readBus y (qB+(m+1)*z64 n) (pW n)=0) Act _ ψm
         (fun x=>readBus x (qB+m*z64 n) (pW n)=0) (1 - 1 / (8*((n:ℝ)+1))) hCleanAct
         (fun x hx=>by
           have ⟨cz0,cz1,c0,c1,ck,cq,cX,ccl⟩:=hStepClean x hx
           by_cases hu:readBus x (qB+m*z64 n) (pW n)=0
           . simp only[hu,↓reduceIte]
             have hge:=q76 hsB hz'sB (by omega) (by omega) (by omega) (by omega)
               (by omega) (by omega) (by omega) (by omega) (by omega) (hStepV m (by omega)) x
               cz0 cz1 c0 c1 ck cq ccl (by rw[cX];exact hXlt) (by rw[cX];exact hXodd)
               hA hB hABc (by rw[cX];exact hABe)
             rw[hUpos] at hge
             have hmass:=q25 (fun y=>readBus y (qB+(m+1)*z64 n) (pW n)=0)
               (toQGateList (stepRaw m) (hStepV m (by omega))) x
             have hcompl:probEvent (fun y=>¬ readBus y (qB+(m+1)*z64 n) (pW n)=0)
                 (runQ (toQGateList (stepRaw m) (hStepV m (by omega))) (ket x)) =
                 probEvent (fun y=>0<readBus y (qB+(m+1)*z64 n) (pW n))
                 (runQ (toQGateList (stepRaw m) (hStepV m (by omega))) (ket x)):=by
               unfold probEvent;exact Finset.sum_congr rfl fun y _=>by simp[Nat.pos_iff_ne_zero]
             linarith
           . simp only[hu,↓reduceIte]
             have hzero':probEvent (fun y=>readBus y (qB+(m+1)*z64 n) (pW n)=0)
                 (runQ (toQGateList (stepRaw m) (hStepV m (by omega))) (ket x))=0:=
               q12 _ fun y hy=>by
                 have hsc:=q37 hsB hz'sB (by omega) (by omega) (by omega) (by omega)
                   (by omega) (by omega) (by omega) (by omega) (by omega) (hStepV m (by omega)) x
                   cz0 cz1 c0 c1 ck cq (by rw[cX];exact h2X) ccl y hy
                 rw[hUpos,hPpos] at hsc
                 have:=hsc.2.2.2 (Nat.pos_of_ne_zero hu);omega
             linarith)
       have h1mp:0<=1 - 1 / (8*((n:ℝ)+1)):=by
         have:(1:ℝ)<=8*((n:ℝ)+1):=by linarith [show (0:ℝ)<=n by positivity]
         have:1 / (8*((n:ℝ)+1))<=1:=by rw[div_le_one (by positivity)];exact this
         linarith
       calc probEvent (fun y=>readBus y (qB+(m+1)*z64 n) (pW n)=0) _
           <= (1 - 1 / (8*((n:ℝ)+1)))*probEvent (fun y=>readBus y (qB+m*z64 n) (pW n)=0) ψm:=hle
         _<=(1 - 1 / (8*((n:ℝ)+1)))*(1 - 1 / (8*((n:ℝ)+1))) ^ m:=
             mul_le_mul_of_nonneg_left (hFail hXlt hXodd ⟨A,B,hA,hB,hABc,hABe⟩) h1mp
         _=(1 - 1 / (8*((n:ℝ)+1))) ^ (m+1):=by rw[pow_succ']
 have hEqRaw:z27.gates [qB,n,z0,z1,sB,z',zeroBus,oneBus,kBus,qBus,X]=prefRaw (pR n):=by
   dsimp only[z27,qIter,QBlock.comp,prefRaw,stepRaw]
   simp only[nA,nM,vR,vW,vTrialW,r0,rS,List.tail_cons]
 have ⟨hS,hF⟩:=hInd (pR n) le_rfl
 dsimp only
 rw[z67 hEqRaw hv (hPrefV (pR n) le_rfl)]
 refine⟨hS,fun hXlt hXodd hAB=>le_trans (hF hXlt hXodd hAB) ?_⟩
 have hp1:1 / (8*((n:ℝ)+1))<=1:=by
   rw[div_le_one (by positivity)];linarith [show (0:ℝ)<=n by positivity]
 have hb:=Phase2.bernoulli_amp_bound n (p:=1 / (8*((n:ℝ)+1))) le_rfl hp1
 rw[show pR n=64*(n+1) ^ 2 by dsimp[pR];ring]
 exact hb
def eQu1 (w n:NE):NE:=32*w+13+ePp w n+eDm w
def z80 (W n:ℕ):ℕ:=32*W+13+ppL W n+dmL W
@[simp] lemma vQu1 (w n v):(eQu1 w n).val v=z80 (w.val v) (n.val v):=rfl
def eQu2a (w:NE):NE:=12*w+30
def z70 (W:ℕ):ℕ:=12*W+30
@[simp] lemma vQu2a (w v):(eQu2a w).val v=z70 (w.val v):=rfl
def eQu2b (w:NE):NE:=66*w+6
def z74 (W:ℕ):ℕ:=66*W+6
@[simp] lemma vQu2b (w v):(eQu2b w).val v=z74 (w.val v):=rfl
def eSu (w:NE):NE:=72*w+18
def suL (W:ℕ):ℕ:=72*W+18
@[simp] lemma vSu (w v):(eSu w).val v=suL (w.val v):=rfl
def eQu3 (w s:NE):NE:=w+s*eSu w+2*(s+2)*w
def qu3L (W S:ℕ):ℕ:=W+S*suL W+2*(S+2)*W
@[simp] lemma vQu3 (w s v):(eQu3 w s).val v=qu3L (w.val v) (s.val v):=rfl
def eUpd (w n s:NE):NE:=eQu1 w n+eQu2a w+eQu2b w+eQu3 w s
def updL (W n S:ℕ):ℕ:=z80 W n+z70 W+z74 W+qu3L W S
@[simp] lemma vUpd (w n s v):(eUpd w n s).val v=updL (w.val v) (n.val v) (s.val v):=rfl
abbrev z75 (v:Env):Prop:=
 R 2 v<R 0 v/\R 3 v<R 0 v/\B 5 4 v/\B 6 4 v/\B 7 4 v /\
 B 8 4 v/\B 9 4 v/\B 10 4 v/\B 11 4 v
def uQU1:UB z75 (R 0):=
 let p1:=v0+26*v4+7+ePp v4 v1
 uS (uC (uC (uC (uC (uC (uC (uC (u0 ubLt (a4 v3 v4 v10 v9) (fun _ h=>by simp[z75] at h ⊢;omega))
   ubLt (a4 v3 v4 v7 v8) (fun _ h=>by simp[z75] at h ⊢;omega))
   ubEven (a1 v8) (fun _ h=>by simp[z75] at h ⊢;omega))
   ubShr1 (a3 v2 v4 v8) (fun _ h=>by simp[z75] at h ⊢;omega))
   ubPerfectPower (a5 v2 v3 v4 v1 v8) (fun _ h=>by simp[z75] at h ⊢;omega))
   ubZeroTest (a3 v2 v4 (p1 - v4)) (fun _ h=>by simp[z75,p1,ppL] at h ⊢;omega))
   ubZeroTest (a3 v2 v4 v11) (fun _ h=>by simp[z75] at h ⊢;omega))
   ubDivMod (a4 v3 v4 v8 v11) (fun _ h=>by simp[z75] at h ⊢;omega))
   (eQu1 v4 v1) (fun _=>by simp[z80];omega)
@[simp] lemma uQU1_len (v):uQU1.len v=z80 (R 4 v) (R 1 v):=rfl
abbrev z65 (v:Env):Prop:=
 R 2 v<R 0 v/\B 4 3 v/\B 5 3 v/\R 6 v+z80 (R 3 v) (R 1 v)<=R 0 v
def uQU2a:UB z65 (R 0):=
 uS (uC (uC (uC (uC (uC (uC (uC (u0 ubLt (a4 v2 v3 v4 v5) (fun _ h=>by simp[z65] at h ⊢;omega))
   uA4 (a4 (v6+12*v3+2) (v6+24*v3+5) (v6+24*v3+6) (v6+24*v3+6))
     (fun _ h=>by simp[z65,z80] at h ⊢;omega))
   ubNot (a1 (v0+12*v3+8)) (fun _ _=>by simp;omega))
   uA4 (a4 (v6+12*v3+2) (v0+12*v3+2) (v0+12*v3+9) (v6+29*v3+8+ePp v3 v1))
     (fun _ h=>by simp[z65,z80] at h ⊢;omega))
   uA4 (a4 (v6+12*v3+2) (v0+12*v3+2) (v0+12*v3+9) (v6+29*v3+9+ePp v3 v1))
     (fun _ h=>by simp[z65,z80] at h ⊢;omega))
   ubAnd (a2 (v0+12*v3+21) (v6+32*v3+11+ePp v3 v1))
     (fun _ h=>by simp[z65,z80] at h ⊢;omega))
   ubOr (a2 (v0+12*v3+8) (v0+12*v3+23)) (fun _ _=>by simp;omega))
   ubOr (a2 (v0+12*v3+26) (v0+12*v3+15)) (fun _ _=>by simp;omega))
   (eQu2a v3) (fun _=>by simp[z70])
@[simp] lemma uQU2a_len (v):uQU2a.len v=z70 (R 3 v):=rfl
abbrev z63 (v:Env):Prop:=
 R 2 v<R 0 v/\B 4 3 v/\B 5 3 v/\B 6 3 v/\B 7 3 v /\
 R 8 v+z80 (R 3 v) (R 1 v)<=R 0 v/\R 9 v+z70 (R 3 v)<=R 0 v
def uQU2b:UB z63 (R 0):=
 uS (uC (uC (uC (uC (uC (uC (uC
   (u0 ubMux (a4 v3 (v9+12*v3+15) (v8+26*v3+7+ePp v3 v1 - v3) v7)
     (fun _ h=>by simp[z63,z80,z70,ppL] at h ⊢;omega))
   ubMux (a4 v3 (v9+12*v3+8) v4 (v0+5*v3))
     (fun _ h=>by simp[z63,z70] at h ⊢;omega))
   ubMux (a4 v3 (v9+12*v3+8) (v8+25*v3+7) (v8+eQu1 v3 v1 - 2*v3))
     (fun _ h=>by simp[z63,z80,z70,dmL] at h ⊢;omega))
   ubAdd1Bit (a4 v2 v3 v5 v2) (fun _ h=>by simp[z63] at h ⊢;omega))
   ubAdd1Bit (a4 v2 v3 (v0+29*v3+2) v2) (fun _ h=>by simp[z63] at h ⊢;omega))
   ubMux (a4 v3 (v9+12*v3+15) (v0+29*v3+2) v5) (fun _ h=>by simp[z63,z70] at h ⊢;omega))
   ubMux (a4 v3 (v9+12*v3+26) (v0+41*v3+4) (v0+47*v3+4))
     (fun _ h=>by simp[z63,z70] at h ⊢;omega))
   ubAdd1Bit (a4 v2 v3 v6 v2) (fun _ h=>by simp[z63] at h ⊢;omega))
   (eQu2b v3) (fun _=>by simp[z74];omega)
@[simp] lemma uQU2b_len (v):uQU2b.len v=z74 (R 3 v):=rfl
abbrev P_su (v:Env):Prop:=
 T 1 v/\B 3 2 v/\B 4 2 v/\B 5 2 v/\B 6 2 v/\T 7 v/\T 8 v/\B 9 2 v/\B 10 2 v
def z30:UB P_su (R 0):=
 uS (uC (uC (uC (uC (uC (uC (u0 ubEq (a4 v1 v2 v4 v5) (fun _ h=>by simp[P_su] at h ⊢;omega))
   ubAnd (a2 (v0+24*v2+5) v7) (fun _ h=>by simp[P_su] at h ⊢;omega))
   ubEq (a4 v1 v2 v4 v6) (fun _ h=>by simp[P_su] at h ⊢;omega))
   ubAnd (a2 (v0+48*v2+13) v8) (fun _ h=>by simp[P_su] at h ⊢;omega))
   ubMux (a4 v2 (v0+48*v2+15) v10 v3) (fun _ h=>by simp[P_su] at h ⊢;omega))
   ubMux (a4 v2 (v0+24*v2+7) v9 (v0+53*v2+16)) (fun _ h=>by simp[P_su] at h ⊢;omega))
   ubAdd1Bit (a4 v1 v2 v4 v1) (fun _ h=>by simp[P_su] at h ⊢;omega))
   (eSu v2) (fun _=>by simp[suL];omega)
@[simp] lemma uSlotUpd_len (v):z30.len v=suL (R 2 v):=rfl
abbrev z73 (v:Env):Prop:=
 T 1 v/\R 4 v+R 3 v*R 2 v<=R 0 v/\B 5 2 v/\B 6 2 v /\
 T 7 v/\T 8 v/\B 9 2 v/\B 10 2 v/\B 11 2 v/\B 12 2 v
def uQU3:UB z73 (R 0):=
 let lpUpd:UB (fun v=>R 2 v<=R 0 v/\z73 v) (R 0):=
   uL v3 (eSu v2) z30
     (a10 (lf v1) (lf v2) (lf v4+v0*lf v2) (lf v0+v0*lf (eSu v2) - lf v2)
       (lf v5) (lf v6) (lf v7) (lf v8) (lf v9) (lf v10))
     (fun u h=>by
       simp only[P_su,z73,T,B,nA,nS,nM,vSu,r0,rS] at h ⊢
       have hm:R 0 u*R 2 u.tail+R 2 u.tail<=R 3 u.tail*R 2 u.tail:=by
         rw[show R 0 u*R 2 u.tail+R 2 u.tail=(R 0 u+1)*R 2 u.tail by ring]
         exact Nat.mul_le_mul_right _ (by omega)
       omega)
 let lpInv:UB (fun v=>R 2 v*R 1 v<=R 0 v/\R 3 v+R 2 v*suL (R 1 v)<=R 0 v) (R 0):=
   uL v2 v1 ubBitNot (a2 (lf v1) (lf v3+v0*lf (eSu v1)+59*lf v1+16))
     (fun u h=>by
       simp only[B,nA,nM,nK,vSu,r0,rS] at h ⊢
       have hm:R 0 u*suL (R 1 u.tail)+suL (R 1 u.tail)<=R 2 u.tail*suL (R 1 u.tail):=by
         rw[show R 0 u*suL (R 1 u.tail)+suL (R 1 u.tail)=(R 0 u+1)*suL (R 1 u.tail) by ring]
         exact Nat.mul_le_mul_right _ (by omega)
       dsimp[suL] at h hm ⊢;omega)
 let invB:=v0+v2+v3*eSu v2
 uS (uC (uC (uC (uC (uC (u0 ubConst0Bus (a2 v1 v2) (fun _ h=>by simp[z73] at h ⊢;omega))
   lpUpd (a12 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12) (fun _ h=>by simp[z73] at h ⊢;omega))
   lpInv (a3 v2 v3 (v0+v2)) (fun v _=>by
     simp only[uC_len,u0_len,ubConst0Bus_len,lpUpd,uL,nA,nM,vSu,r0,rS]
     have hge:R 2 v<=suL (R 2 v):=by dsimp[suL];omega
     have hmul:R 3 v*R 2 v<=R 3 v*suL (R 2 v):=Nat.mul_le_mul_left _ hge
     exact⟨by omega,by omega⟩))
   ubBitNot (a2 v2 v11) (fun _ h=>by
     simp only[z73,B,uC_len,u0_len,ubConst0Bus_len,lpUpd,lpInv,uL,nA,nM,vSu,r0,rS] at h ⊢;omega))
   ubBitNot (a2 v2 v12) (fun _ h=>by
     simp only[z73,B,uC_len,u0_len,ubConst0Bus_len,ubBitNot_len,lpUpd,lpInv,uL,nA,nM,vSu,r0,rS] at h ⊢;omega))
   ubBitNot (a2 ((v3+2)*v2) invB) (fun v _=>by
     simp only[B,uC_len,u0_len,ubConst0Bus_len,ubBitNot_len,lpUpd,lpInv,uL,invB,
       nA,nM,nK,vSu,r0,rS]
     have:(R 3 v+2)*R 2 v=R 3 v*R 2 v+R 2 v+R 2 v:=by ring
     omega))
   (eQu3 v2 v3) (fun v=>by
     simp only[uC_len,u0_len,ubConst0Bus_len,ubBitNot_len,lpUpd,lpInv,uL,eQu3,
       nA,nM,nK,vSu,r0,rS]
     ring)
@[simp] lemma uQU3_len (v):uQU3.len v=qu3L (R 2 v) (R 3 v):=rfl
abbrev z68 (v:Env):Prop:=
 R 2 v<R 0 v/\R 3 v<R 0 v/\B 6 4 v/\B 7 4 v/\B 8 4 v /\
 R 9 v+R 5 v*R 4 v<=R 0 v/\B 10 4 v/\B 11 4 v/\B 12 4 v/\B 13 4 v
def q84:UB z68 (R 0):=
 let q2aB:=v0+eQu1 v4 v1
 let q2bB:=q2aB+eQu2a v4
 uS (uC (uC (uC (u0 uQU1 (a11 v1 v2 v3 v4 v6 v7 v8 v10 v11 v12 v13) (fun _ h=>by simp[z68,z75] at h ⊢;omega))
   uQU2a (a6 v1 v3 v4 v7 v10 v0) (fun _ h=>by simp[z68,z65] at h ⊢;omega))
   uQU2b (a9 v1 v3 v4 v8 v11 v12 v13 v0 q2aB) (fun _ h=>by simp[z68,z63,q2aB] at h ⊢;omega))
   uQU3 (a12 v3 v4 v5 v9 v11 (q2bB+29*v4+2) (q2aB+12*v4+29) (q2aB+12*v4+26)
     (q2bB+11*v4) (q2bB+17*v4) (q2bB+53*v4+4) (q2bB+65*v4+6))
     (fun _ h=>by simp[z68,z73,q2bB,q2aB,z70,z74] at h ⊢;omega))
   (eUpd v4 v1 v5) (fun _=>by simp[updL])
@[simp] lemma ubQueueUpdate_len (v):q84.len v=updL (R 4 v) (R 1 v) (R 5 v):=rfl
lemma q89 {w:ℕ->Fin 2} {b z1 W prevSlot jBus tail tailP1 do1 do2 val1 val2:ℕ}
   (hz1:w z1=1) (h:HB w b (z30.code [b,z1,W,prevSlot,jBus,tail,tailP1,do1,do2,val1,val2])) :
   V w W (b+59*W+16) =
     (if V w W jBus=V w W tail/\w do1=1 then V w W val1
      else if V w W jBus=V w W tailP1/\w do2=1 then V w W val2
      else V w W prevSlot) /\
   V w W (b+suL W - W)=(V w W jBus+1) % 2 ^ W:=by
 dsimp only[z30,uS] at h
 have ⟨h,h6⟩:=hs h;have ⟨h,h5⟩:=hs h;have ⟨h,h4⟩:=hs h
 have ⟨h,h3⟩:=hs h;have ⟨h,h2⟩:=hs h;have ⟨h0',h1⟩:=h0c h
 simp only[uC_len,u0_len,ubEq_len,ubAnd_len,ubMux_len,nA,nM,nK,r0,rS] at h0' h1 h2 h3 h4 h5 h6
 have heqT:=ubEq_sat hz1 h0'.val
 have hw1:=wE (b+24*W+7) (ubAnd_sat h1.val)
 have heqT1:=wE (b+48*W+13) (ubEq_sat hz1 h2.val)
 have hw2:=wE (b+48*W+15) (ubAnd_sat h3.val)
 have hsA:=rE (b+53*W+16) (ubMux_sat h4.val)
 have hns:=rE (b+59*W+16) (ubMux_sat h5.val)
 have hjn:=rE (b+suL W - W) (ubAdd1Bit_sat hz1 h6.val) (by dsimp[suL];omega)
 rw[hz1,Fin.val_one] at hjn
 refine⟨?_,hjn⟩
 rw[hns,hw1,heqT,hsA,hw2,heqT1]
 by_cases c1:V w W jBus=V w W tail <;> by_cases c2:V w W jBus=V w W tailP1 <;>
   generalize w do1=d1 <;> generalize w do2=d2 <;>
   fin_cases d1 <;> fin_cases d2 <;> simp[c1,c2]
set_option maxHeartbeats 1200000 in
lemma q38 {w:ℕ->Fin 2}
   {b n z0 z1 W S zeroBus oneBus twoBus prevSt X tail iBus u N:ℕ}
   (hz0:w z0=0) (hz1:w z1=1) (hnW:n+2<=W) (hSW:S+2<2 ^ W)
   (h1B:V w W oneBus=1) (h2B:V w W twoBus=2)
   (hNlt:N<2 ^ n)
   (hSlotBd:∀ j<S,V w W (prevSt+j*W)<=max N 1)
   (hXeq:V w W X<=max N 1)
   (huSnd:V w W u=0\/(1<V w W u/\V w W u<V w W X/\V w W u ∣ V w W X))
   (h:HB w b (q84.code [b,n,z0,z1,W,S,zeroBus,oneBus,twoBus,prevSt,X,tail,iBus,u])) :
   let st':=b+updL W n S - (S+2)*W
   let slots':ℕ->ℕ:=fun j=>V w W (st'+j*W)
   let tail':=V w W (st'+S*W)
   let i':=V w W (st'+(S+1)*W)
   (∀ j<S,slots' j<=max N 1) /\
   i'=(V w W iBus+1) % 2 ^ W /\
   (1<=N->V w W iBus<S->V w W X=V w W (prevSt+V w W iBus*W) ->
     Phase2.QueueGood N S (fun j=>V w W (prevSt+j*W)) (V w W tail) (V w W iBus) ->
     ((V w W tail<=V w W iBus\/V w W X<=1\/(V w W X).Prime \/
       (2 ∣ V w W X/\2<V w W X) \/
       (∃ r e,2<=r/\2<=e/\r ^ e=V w W X)\/0<V w W u) ->
      Phase2.QueueGood N S slots' tail' (V w W iBus+1))):=by
 have hW2:2<=W:=by omega
 have h2W:2 ^ (n+2)<=2 ^ W:=Nat.pow_le_pow_right (by decide) hnW
 have h4n:2 ^ (n+2)=4*2 ^ n:=by rw[pow_add];ring
 have h2max:2*max N 1<2 ^ W:=by omega
 have hXlt_of:1<V w W X->V w W X<2 ^ n:=fun h1=>by
   have:N<=max N 1:=le_max_left _ _
   rcases le_or_gt N 1 with hN1 | hN2
   . rw[max_eq_right hN1] at hXeq;omega
   . rw[max_eq_left (by omega)] at hXeq;omega
 have hh:=h
 dsimp only[q84,uS] at hh
 have ⟨hh,hQ3⟩:=hs hh;have ⟨hh,hQ2b⟩:=hs hh;have ⟨hQ1,hQ2a⟩:=h0c hh
 simp only[uC_len,u0_len,uQU1_len,uQU2a_len,uQU2b_len,nA,nM,nK,vQu1,vQu2a,r0,rS] at hQ1 hQ2a hQ2b hQ3
 set q2aB:=b+z80 W n
 set q2bB:=q2aB+z70 W
 set q3B:=q2bB+z74 W
 dsimp only[uQU1,uS] at hQ1
 have ⟨hQ1,hDiv⟩:=hs hQ1;have ⟨hQ1,hUZ⟩:=hs hQ1;have ⟨hQ1,hPPZ⟩:=hs hQ1
 have ⟨hQ1,hPP⟩:=hs hQ1;have ⟨hQ1,hShr⟩:=hs hQ1;have ⟨hQ1,hEv⟩:=hs hQ1
 have ⟨hLtT,hLt2⟩:=h0c hQ1
 simp only[uC_len,u0_len,ubLt_len,ubEven_len,ubShr1_len,ubPerfectPower_len,
   ubZeroTest_len,nA,nS,nM,nK,vPp,r0,rS] at hLtT hLt2 hEv hShr hPP hPPZ hUZ hDiv
 have hiLtT:=ubLt_sat hz1 hLtT.val
 have hgt2:=wE (b+24*W+5) (ubLt_sat hz1 hLt2.val);rw[h2B] at hgt2
 have hisEv:=wE (b+24*W+6) (ubEven_sat (W:=W) (by omega) hEv.val)
 have hxHalf:=rE (b+25*W+7) (ubShr1_sat hz0 hShr.val)
 set ppR:=b+26*W+7+ppL W n - W
 have hppNZ:=wE (b+29*W+8+ppL W n) (ubZeroTest_sat hz0 hPPZ.val).1 (by omega)
 have hppZ:=wE (b+29*W+9+ppL W n) (ubZeroTest_sat hz0 hPPZ.val).2 (by omega)
 have huNZ:=wE (b+32*W+11+ppL W n) (ubZeroTest_sat hz0 hUZ.val).1
 have hpp_sat:1<V w W X ->
     (0<V w W ppR->2<=V w W ppR/\V w W ppR<V w W X/\∃ e,2<=e/\V w W ppR ^ e=V w W X) /\
     ((∃ r e,2<=r/\2<=e/\r ^ e=V w W X)->0<V w W ppR):=fun hX1=>by
   have:=ubPerfectPower_sat hz0 hz1 hnW (hXlt_of hX1) hPP.val
   dsimp only at this
   rwa[show b+(12*W+3+(12*W+3)+1+2*W)+ppL W n - W=ppR by dsimp[ppR];omega] at this
 have hxDivU:0<V w W u->V w W (b+z80 W n - 2*W)=V w W X / V w W u:=fun huP=>by
   have huB:2*V w W u<=2 ^ W:=by
     rcases huSnd with h0 | ⟨_,hlt,_⟩
     . omega
     . omega
   exact rE (b+z80 W n - 2*W) (ubDivMod_sat hz1 huP huB hDiv.val).1 (by dsimp[z80,dmL];omega)
 dsimp only[uQU2a,uS] at hQ2a
 have ⟨hQ2a,hDo1⟩:=hs hQ2a;have ⟨hQ2a,hDo2⟩:=hs hQ2a;have ⟨hQ2a,hDoSp⟩:=hs hQ2a
 have ⟨hQ2a,hPreSp⟩:=hs hQ2a;have ⟨hQ2a,hDoPP⟩:=hs hQ2a;have ⟨hQ2a,hNotEv⟩:=hs hQ2a
 have ⟨hLt1,hDoEv⟩:=h0c hQ2a
 simp only[uC_len,u0_len,ubLt_len,uA4_len,ubNot_len,ubAnd_len,ubOr_len,nA,nM,nK,vPp,r0,rS] at hLt1 hDoEv hNotEv hDoPP hPreSp hDoSp hDo2 hDo1
 have hgt1:=wE (q2aB+12*W+2) (ubLt_sat hz1 hLt1.val);rw[h1B] at hgt1
 have hdoEv:=wE (q2aB+12*W+8) (uA4_sat hDoEv.val)
 have hnotEv:=wE (q2aB+12*W+9) (ubNot_sat hNotEv.val)
 have hdoPP:=wE (q2aB+12*W+15) (uA4_sat hDoPP.val)
 have hpreSp:=wE (q2aB+12*W+21) (uA4_sat hPreSp.val)
 have hdoSp:=wE (q2aB+12*W+23) (ubAnd_sat hDoSp.val)
 have hdo2:=wE (q2aB+12*W+26) (ubOr_sat hDo2.val)
 have hdo1:=wE (q2aB+12*W+29) (ubOr_sat hDo1.val)
 let bEv:Prop:=V w W iBus<V w W tail/\2<V w W X/\V w W X % 2=0
 let bPP:Prop:=V w W iBus<V w W tail/\1<V w W X/\¬ bEv/\0<V w W ppR
 let bSp:Prop:=V w W iBus<V w W tail/\1<V w W X/\¬ bEv/\V w W ppR=0/\0<V w W u
 have hEvF:w (q2aB+12*W+8)=if bEv then 1 else 0:=by
   rw[hdoEv,hiLtT,hgt2,hisEv];simp only[f1,bEv]
   by_cases c1:V w W iBus<V w W tail <;> by_cases c2:2<V w W X <;>
     by_cases c3:V w W X % 2=0 <;> simp[c1,c2,c3]
 have hNotEvF:w (q2aB+12*W+9)=if ¬ bEv then 1 else 0:=by
   rw[hnotEv,hEvF];by_cases h:bEv <;> simp[h]
 have hPPF:w (q2aB+12*W+15)=if bPP then 1 else 0:=by
   rw[hdoPP,hiLtT,hgt1,hNotEvF,hppNZ];simp only[f1,bPP]
   by_cases c1:V w W iBus<V w W tail <;> by_cases c2:1<V w W X <;>
     by_cases c3:bEv <;> by_cases c4:V w W ppR=0 <;> simp[c1,c2,c3,c4,Nat.pos_iff_ne_zero]
 have hSpF:w (q2aB+12*W+23)=if bSp then 1 else 0:=by
   rw[hdoSp,hpreSp,hiLtT,hgt1,hNotEvF,hppZ,huNZ];simp only[f1,bSp]
   by_cases c1:V w W iBus<V w W tail <;> by_cases c2:1<V w W X <;>
     by_cases c3:bEv <;> by_cases c4:V w W ppR=0 <;> by_cases c5:V w W u=0 <;>
     simp[c1,c2,c3,c4,c5,Nat.pos_iff_ne_zero]
 have hDo2F:w (q2aB+12*W+26)=if bEv\/bSp then 1 else 0:=by
   rw[hdo2,hEvF,hSpF];simp only[f1]
 have hDo1F:w (q2aB+12*W+29)=if bEv\/bSp\/bPP then 1 else 0:=by
   rw[hdo1,hDo2F,hPPF];simp only[f1,or_assoc]
 have hq2bE:b+(z80 W n+z70 W)=q2bB:=by dsimp[q2bB,q2aB];omega
 rw[hq2bE] at hQ2b
 dsimp only[uQU2b,uS] at hQ2b
 have ⟨hQ2b,hNewI⟩:=hs hQ2b;have ⟨hQ2b,hNewT⟩:=hs hQ2b;have ⟨hQ2b,hNtA⟩:=hs hQ2b
 have ⟨hQ2b,hTP2⟩:=hs hQ2b;have ⟨hQ2b,hTP1⟩:=hs hQ2b;have ⟨hQ2b,hVal2⟩:=hs hQ2b
 have ⟨hV1a,hVal1⟩:=h0c hQ2b
 simp only[uC_len,u0_len,ubMux_len,ubAdd1Bit_len,nA,nS,nM,nK,vPp,vQu1,r0,rS] at hV1a hVal1 hVal2 hTP1 hTP2 hNtA hNewT hNewI
 have hv1a:=ubMux_sat hV1a.val
 have hval1:=rE (q2bB+11*W) (ubMux_sat hVal1.val) (by dsimp[q2bB];omega)
 have hval2:=rE (q2bB+17*W) (ubMux_sat hVal2.val) (by dsimp[q2bB];omega)
 have htp1:=rE (q2bB+29*W+2) (ubAdd1Bit_sat hz1 hTP1.val) (by dsimp[q2bB];omega)
 rw[hz1,Fin.val_one] at htp1
 have htp2:=rE (q2bB+41*W+4) (ubAdd1Bit_sat hz1 hTP2.val) (by dsimp[q2bB];omega)
 rw[hz1,Fin.val_one] at htp2
 have hntA:=rE (q2bB+47*W+4) (ubMux_sat hNtA.val) (by dsimp[q2bB];omega)
 have hnewT:=rE (q2bB+53*W+4) (ubMux_sat hNewT.val) (by dsimp[q2bB];omega)
 have hnewI:=rE (q2bB+65*W+6) (ubAdd1Bit_sat hz1 hNewI.val) (by dsimp[q2bB];omega)
 rw[hz1,Fin.val_one] at hnewI
 dsimp only[uQU3,uS] at hQ3
 have ⟨hQ3,hFinInv⟩:=hs hQ3;have ⟨hQ3,hInvI⟩:=hs hQ3;have ⟨hQ3,hInvT⟩:=hs hQ3
 have ⟨hQ3,hInvS⟩:=hs hQ3;have ⟨hJ0,hLpUpd⟩:=h0c hQ3
 have hj0:=ubConst0Bus_sat hz1 hJ0.val
 have hlpU:=hL hLpUpd
 have hlpI:=hL hInvS
 simp only[uC_len,u0_len,ubConst0Bus_len,ubBitNot_len,uL,nA,nS,nM,nK,vSu,r0,rS] at hlpU hlpI hInvT hInvI hFinInv
 have hq3E:b+(z80 W n+z70 W+z74 W)=q3B:=by dsimp[q3B,q2bB,q2aB];omega
 rw[hq3E] at hj0 hlpU hlpI hInvT hInvI hFinInv
 have hInvLoop:∀ j ≤ S,V w W (q3B+j*suL W)=j:=fun j hj=>by
   induction j with
   | zero=>simpa using hj0
   | succ j ih=>
     have hst:=hlpU j (by omega);simp only[r0,rS,List.tail_cons] at hst
     rw[show q3B+W+j*suL W - W=q3B+j*suL W by omega] at hst
     have hres:=(q89 hz1 hst).2
     rw[ih (by omega),Nat.mod_eq_of_lt (by omega)] at hres
     exact rE (q3B+(j+1)*suL W) hres (by rw[add_mul,one_mul];dsimp[suL];omega)
 have hSlotVal:∀ j<S,
     V w W (q3B+W+j*suL W+59*W+16) =
       (if j=V w W tail/\w (q2aB+12*W+29)=1 then V w W (q2bB+11*W)
        else if j=V w W (q2bB+29*W+2)/\w (q2aB+12*W+26)=1 then V w W (q2bB+17*W)
        else V w W (prevSt+j*W)):=fun j hj=>by
   have hst:=hlpU j hj;simp only[r0,rS,List.tail_cons] at hst
   rw[show q3B+W+j*suL W - W=q3B+j*suL W by omega] at hst
   have hres:=(q89 hz1 hst).1
   rw[hInvLoop j (by omega)] at hres;exact hres
 set invB:=q3B+W+S*suL W
 set st':=b+updL W n S - (S+2)*W
 have hst'E:q3B+(W+S*suL W+S*W+W+W)=st':=by
   dsimp[st',q3B,q2bB,q2aB,updL,qu3L]
   have:2*(S+2)*W=(S+2)*W+(S+2)*W:=by ring
   have:(S+2)*W=S*W+W+W:=by ring
   omega
 have hFinBits:=ubBitNot_bits hFinInv.val
 have hPackCopy:∀ k (hk:k<S+2) (src:ℕ),
     (∀ i<W,w (invB+k*W+i)=1 - w (src+i))->V w W (st'+k*W)=V w W src:=fun k hk src hinv=>
   readNat_eq_of_bits fun i hi=>by
     have h1':=hFinBits (k*W+i) (by nlinarith)
     rw[hst'E,show st'+(k*W+i)=st'+k*W+i by omega,
         show q3B+W+S*suL W+(k*W+i)=invB+k*W+i by dsimp[invB];omega] at h1'
     rw[h1',hinv i hi];generalize w (src+i)=c;fin_cases c <;> decide
 have hOutSlot:∀ j<S,V w W (st'+j*W) =
     (if j=V w W tail/\w (q2aB+12*W+29)=1 then V w W (q2bB+11*W)
      else if j=V w W (q2bB+29*W+2)/\w (q2aB+12*W+26)=1 then V w W (q2bB+17*W)
      else V w W (prevSt+j*W)):=fun j hj=>by
   rw[← hSlotVal j hj]
   exact hPackCopy j (by omega) _ fun i hi=>by
     have h1':=ubBitNot_bits (hlpI j hj).val i hi
     simp only[r0,rS,List.tail_cons] at h1'
     rwa[show q3B+(W+S*suL W)+j*W+i=invB+j*W+i by dsimp[invB];omega] at h1'
 have hOutTail:V w W (st'+S*W)=V w W (q2bB+53*W+4):=
   hPackCopy S (by omega) _ fun i hi=>by
     have h1':=ubBitNot_bits hInvT.val i hi
     rwa[show q3B+(W+S*suL W+S*W)+i=invB+S*W+i by dsimp[invB];omega] at h1'
 have hOutI:V w W (st'+(S+1)*W)=(V w W iBus+1) % 2 ^ W:=by
   rw[← hnewI]
   exact hPackCopy (S+1) (by omega) _ fun i hi=>by
     have h1':=ubBitNot_bits hInvI.val i hi
     rwa[show q3B+(W+S*suL W+S*W+W)+i=invB+(S+1)*W+i by rw[add_mul,one_mul];dsimp[invB];omega] at h1'
 have hVal1Bd:w (q2aB+12*W+29)=1->V w W (q2bB+11*W)<=max N 1:=fun h1'=>by
   rw[hDo1F,f1] at h1'
   rw[hval1,hEvF,h2B,hv1a,hPPF]
   rcases h1' with hev | hsp | hpp
   . simp only[hev,↓reduceIte];omega
   . have hnotE:¬ bEv:=hsp.2.2.1
     have hnotP:¬ bPP:=fun hp=>by have:=hsp.2.2.2.1;have:=hp.2.2.2;omega
     simp only[hnotE,hnotP,Fin.zero_ne_one,↓reduceIte]
     rcases huSnd with hu0 | ⟨_,hlt,_⟩
     . have:=hsp.2.2.2.2;omega
     . omega
   . have hnotE:¬ bEv:=hpp.2.2.1
     simp only[hnotE,hpp,Fin.zero_ne_one,↓reduceIte]
     have hlt:=(hpp_sat hpp.2.1).1 hpp.2.2.2
     change V w W ppR<=max N 1;omega
 have hVal2Bd:w (q2aB+12*W+26)=1->V w W (q2bB+17*W)<=max N 1:=fun h2'=>by
   rw[hDo2F,f1] at h2'
   rw[hval2,hEvF,hxHalf]
   rcases h2' with hev | hsp
   . simp only[hev,↓reduceIte];exact le_trans (Nat.div_le_self _ _) hXeq
   . have hnotE:¬ bEv:=hsp.2.2.1
     simp only[hnotE,Fin.zero_ne_one,↓reduceIte,hxDivU hsp.2.2.2.2]
     exact le_trans (Nat.div_le_self _ _) hXeq
 dsimp only
 refine⟨fun j hj=>?_,hOutI,fun hN1 hiS hXat hQG hCase=>?_⟩
 . rw[hOutSlot j hj];split_ifs with c1 c2
   . exact hVal1Bd c1.2
   . exact hVal2Bd c2.2
   . exact hSlotBd j hj
 ·
   have htS:V w W tail<=S:=hQG.2.1
   have htp1E:V w W (q2bB+29*W+2)=V w W tail+1:=by rw[htp1,Nat.mod_eq_of_lt (by omega)]
   have htp2E:V w W (q2bB+41*W+4)=V w W tail+2:=by rw[htp2,htp1E,Nat.mod_eq_of_lt (by omega)]
   have hQG_congr:∀(sl1 sl2:ℕ->ℕ) (t':ℕ),t'<=S->(∀ j<S,sl1 j=sl2 j) ->
       Phase2.QueueGood N S sl1 t' (V w W iBus+1)->Phase2.QueueGood N S sl2 t' (V w W iBus+1):=by
     intro sl1 sl2 t' ht' heq ⟨a1,a2,a3,a4,a5,a6⟩
     refine⟨a1,a2,fun j hj=>by rw[← heq j (by omega)];exact a3 j hj,
       fun p hp hpd=>by obtain⟨j,hj,hjp⟩:=a4 p hp hpd;exact⟨j,hj,by rwa[← heq j (by omega)]⟩,
       by rw[← Finset.sum_congr rfl fun j hj=>congrArg Phase2.qBudget (heq j (by have:=(Finset.mem_Ico.mp hj).2;omega))];exact a5,
       fun j hj h2 hnp p hp hpd=>by
         rw[← heq j (by omega)] at h2 hnp hpd
         obtain⟨m,hm1,hm2,hmp⟩:=a6 j hj h2 hnp p hp hpd
         exact⟨m,hm1,hm2,by rwa[← heq m (by omega)]⟩⟩
   by_cases hEv:bEv
   ·
     have hdvd:2 ∣ V w W X:=Nat.dvd_of_mod_eq_zero hEv.2.2
     have hsp:=Phase2.queue_step_split hQG hEv.1 (by omega:1<2) (by rw[← hXat];exact hEv.2.1)
       (by rw[← hXat];exact hdvd)
     dsimp only at hsp
     have hnt:V w W (st'+S*W)=V w W tail+2:=by
       rw[hOutTail,hnewT,hDo2F,ite_eq_left (Or.inl hEv)];simp only[↓reduceIte];exact htp2E
     rw[hnt]
     refine hQG_congr _ _ _ (by omega) (fun j hj=>?_) hsp.2
     rw[hOutSlot j hj,hDo1F,hDo2F,htp1E,hval1,hval2,hEvF,h2B,hxHalf]
     simp[hEv,hXat]
     by_cases h1:j=V w W tail
     . subst h1;simp
     . by_cases h2:j=V w W tail+1
       . subst h2;simp
       . simp[h1,h2]
   . by_cases hPP:bPP
     ·
       have ⟨hpr2,_,e,he2,hpe⟩:=(hpp_sat hPP.2.1).1 hPP.2.2.2
       have hpw:=Phase2.queue_step_power hQG hPP.1 hpr2 he2 (by rw[← hXat];exact hpe)
       dsimp only at hpw
       have hnotSp:¬ bSp:=fun hs=>by have:=hPP.2.2.2;have:=hs.2.2.2.1;omega
       have hnt:V w W (st'+S*W)=V w W tail+1:=by
         rw[hOutTail,hnewT,hDo2F,ite_eq_right (not_or.mpr ⟨hEv,hnotSp⟩)];simp only[Fin.zero_ne_one,↓reduceIte]
         rw[hntA,hPPF,ite_eq_left hPP];simp only[↓reduceIte];exact htp1E
       rw[hnt]
       refine hQG_congr _ _ _ (by omega) (fun j hj=>?_) hpw.2
       rw[hOutSlot j hj,hDo1F,hDo2F,hval1,hEvF,hv1a,hPPF]
       simp[hEv,hnotSp,hPP]
       by_cases h1:j=V w W tail <;> simp[h1,show V w W (b+26*W+7+ppL W n - W)=V w W ppR from rfl]
     . by_cases hSp:bSp
       ·
         rcases huSnd with hu0 | ⟨hu1,huX,hudvd⟩
         . exact absurd hu0 (by have:=hSp.2.2.2.2;omega)
         have hsp:=Phase2.queue_step_split hQG hSp.1 hu1 (by rw[← hXat];exact huX) (by rw[← hXat];exact hudvd)
         dsimp only at hsp
         have hnt:V w W (st'+S*W)=V w W tail+2:=by
           rw[hOutTail,hnewT,hDo2F,ite_eq_left (Or.inr hSp)];simp only[↓reduceIte];exact htp2E
         rw[hnt]
         refine hQG_congr _ _ _ (by omega) (fun j hj=>?_) hsp.2
         rw[hOutSlot j hj,hDo1F,hDo2F,htp1E,hval1,hval2,hEvF,hv1a,hPPF,hxDivU hSp.2.2.2.2]
         simp[hEv,hPP,hSp,hXat]
         by_cases h1:j=V w W tail
         . subst h1;simp
         . by_cases h2:j=V w W tail+1
           . subst h2;simp
           . simp[h1,h2]
       ·
         have hskip:V w W tail<=V w W iBus\/V w W (prevSt+V w W iBus*W)<=1 \/
             (V w W (prevSt+V w W iBus*W)).Prime:=by
           rcases hCase with h1 | h2 | h3 | h4 | h5 | h6
           . exact Or.inl h1
           . exact Or.inr (Or.inl (by omega))
           . exact Or.inr (Or.inr (by rwa[← hXat]))
           . by_contra hno;push Not at hno
             exact hEv ⟨hno.1,h4.2,Nat.mod_eq_zero_of_dvd h4.1⟩
           . by_contra hno;push Not at hno
             exact hPP ⟨hno.1,by omega,hEv,(hpp_sat (by omega)).2 h5⟩
           . by_contra hno;push Not at hno
             by_cases hpp0:V w W ppR=0
             . exact hSp ⟨hno.1,by omega,hEv,hpp0,h6⟩
             . exact hPP ⟨hno.1,by omega,hEv,Nat.pos_of_ne_zero hpp0⟩
         have hnp:=Phase2.queue_step_noop hQG hskip
         have hnt:V w W (st'+S*W)=V w W tail:=by
           rw[hOutTail,hnewT,hDo2F,ite_eq_right (not_or.mpr ⟨hEv,hSp⟩)];simp only[Fin.zero_ne_one,↓reduceIte]
           rw[hntA,hPPF,ite_eq_right hPP];simp only[Fin.zero_ne_one,↓reduceIte]
         rw[hnt]
         refine hQG_congr _ _ _ htS (fun j hj=>?_) hnp
         rw[hOutSlot j hj,hDo1F,hDo2F]
         simp[hEv,hPP,hSp]
def z55 (n:ℕ):ℕ:=pW n+pR n*z64 n+updL (pW n) n (pS n)
def z51 (n:NE):NE:=eW n+eR n*z52 n+eUpd (eW n) n (eS n)
@[simp] lemma vQStepW (n v):(z51 n).val v=z55 (n.val v):=rfl
def qStepG (n:ℕ):ℕ:=pW n+pR n*z53 n+updL (pW n) n (pS n)
def z45 (n:NE):NE:=eW n+eR n*z49 n+eUpd (eW n) n (eS n)
@[simp] lemma vQStepG (n v):(z45 n).val v=qStepG (n.val v):=rfl
def z18:QBlock:=
 let n:=v1;let W:=eW n;let S:=eS n
 let qB:=z39 n+v0*z51 n
 let prevSt:=qB - (S+2)*W
 let X:=prevSt+v0*W
 let tail:=prevSt+S*W
 let iBus:=prevSt+(S+1)*W
 let updB:=qB+W+eR n*z52 n
 let uBus:=updB - W
 let c0A:=a3 qB v3 W
 let rtA:=a11 qB n v2 v3 v4 v5 v6 v7 v9 v10 X
 let upA:=a14 updB n v2 v3 W S v6 v7 v8 prevSt X tail iBus uBus
 qSeq (qSeq ((qUBlock ubConst0Bus).comp c0A.fn c0A.ok) (z27.comp rtA.fn rtA.ok))
      ((qUBlock q84).comp upA.fn upA.ok)
lemma q75 (v:Env):z18.len v=qStepG (R 1 v):=by
 dsimp only[z18,qSeq,qUBlock,QBlock.comp]
 simp only[ubConst0Bus_len,qRTrials_len,ubQueueUpdate_len,vW,vS,rS]
 rfl
def z86 (n:ℕ):ℕ:=z59 n+pS n*z55 n
def z35 (n:ℕ):ℕ:=z86 n+fvL (pW n) (pS n)
def z82 (n:ℕ):ℕ:=z35 n - 1
def gZ' (n:ℕ):ℕ:=z35 n
def gSB (n:ℕ):ℕ:=z35 n+pW n
def z41 (n:ℕ):ℕ:=z35 n+pW n+z77 (pW n)
def gAnc (n:ℕ):ℕ:=z41 n - n
def egFvB (n:NE):NE:=z39 n+eS n*z51 n
def z21 (n:NE):NE:=egFvB n+eFv (eW n) (eS n)
def egOut (n:NE):NE:=z21 n - 1
def egZ' (n:NE):NE:=z21 n
def egSB (n:NE):NE:=z21 n+eW n
def egTotalW (n:NE):NE:=z21 n+eW n+eCmm (eW n)
def egAnc (n:NE):NE:=egTotalW n - n
@[simp] lemma vgFvB (n v):(egFvB n).val v=z86 (n.val v):=rfl
@[simp] lemma vgMainEnd (n v):(z21 n).val v=z35 (n.val v):=rfl
@[simp] lemma vgOut (n v):(egOut n).val v=z82 (n.val v):=rfl
@[simp] lemma vgZ' (n v):(egZ' n).val v=gZ' (n.val v):=rfl
@[simp] lemma vgSB (n v):(egSB n).val v=gSB (n.val v):=rfl
@[simp] lemma vgTotalW (n v):(egTotalW n).val v=z41 (n.val v):=rfl
@[simp] lemma vgAnc (n v):(egAnc n).val v=gAnc (n.val v):=rfl
lemma z15 (n:ℕ):n+gAnc n=z41 n:=by
 have:=(z11 n).1
 dsimp[gAnc,z41,z35,z86,gZ0] at this ⊢;omega
lemma z46 (n:ℕ):z82 n<n+gAnc n:=by
 rw[z15]
 dsimp[z82,z41,z35,fvL,pW];omega
lemma q52 (n:ℕ):z59 n<=z41 n:=by
 dsimp[z41,z35,z86];omega
abbrev z42 (n:ℕ) (stepIdx:ℕ):Env:=
 [stepIdx,n,gZ0 n,gZ1 n,gSB n,gZ' n,z69 n,z79 n,gTwo n,gK n,gQ n]
lemma q55 {n stepIdx:ℕ} (hi:stepIdx<pS n) :
   QValid (z41 n) (z18.gates (z42 n stepIdx)):=by
 have hb:=z11 n
 have hsm:(stepIdx+1)*z55 n<=pS n*z55 n:=Nat.mul_le_mul_right _ (by omega)
 rw[add_mul,one_mul] at hsm
 have him:stepIdx*pW n+pW n<=pS n*pW n:=by
   rw[show stepIdx*pW n+pW n=(stepIdx+1)*pW n by ring]
   exact Nat.mul_le_mul_right _ (by omega)
 have hS1:(pS n+1)*pW n=pS n*pW n+pW n:=by ring
 have hS2:(pS n+2)*pW n=pS n*pW n+pW n+pW n:=by ring
 have hqSW:z55 n=pW n+pR n*z64 n+updL (pW n) n (pS n):=rfl
 have hqB_ge:z59 n<=z59 n+stepIdx*z55 n:=Nat.le_add_right _ _
 have hqB_end:z59 n+stepIdx*z55 n+z55 n<=gZ' n:=by
   dsimp[gZ',z35,z86];omega
 have hZ'le:gZ' n<=z41 n:=by dsimp[z41,gZ'];omega
 dsimp only[z18,z42,qSeq,QBlock.comp]
 simp only[nA,nS,nM,nK,vgQBase,vW,vS,vR,vQStepW,vTrialW,r0,rS]
 intro g hg
 rcases List.mem_append.mp hg with hg | hg
 . rcases List.mem_append.mp hg with hg | hg
   . exact q83 ubConst0Bus (by simp[T];omega) (by simp only[ubConst0Bus_len,r0,rS];omega) g hg
   . exact q78 (by dsimp[z41,gSB];omega) (by dsimp[gSB,gZ'];omega)
       (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g hg
 . exact q83 q84 (by simp[z68,B];omega)
     (by simp only[ubQueueUpdate_len,r0,rS];omega) g hg
lemma q23 {n stepIdx:ℕ} {Act:ℕ->Prop}
   (hSt:∀ k,z59 n+stepIdx*z55 n<=k->k<z59 n+(stepIdx+1)*z55 n->Act k)
   (hZ':∀ k,gZ' n<=k->k<gZ' n+pW n->Act k)
   (hS:∀ k,gSB n<=k->k<gSB n+z77 (pW n)->Act k) :
   ∀ g ∈ z18.gates (z42 n stepIdx),g.WritesTo Act:=by
 have heq:z59 n+stepIdx*z55 n+z55 n=z59 n+(stepIdx+1)*z55 n:=by ring
 have hqSW:z55 n=pW n+pR n*z64 n+updL (pW n) n (pS n):=rfl
 dsimp only[z18,z42,qSeq,QBlock.comp]
 simp only[nA,nS,nM,nK,vgQBase,vW,vS,vR,vQStepW,vTrialW,r0,rS]
 intro g hg
 rcases List.mem_append.mp hg with hg | hg
 . rcases List.mem_append.mp hg with hg | hg
   . exact q51 ubConst0Bus (fun k h1 h2=>by
       simp only[ubConst0Bus_len,r0,rS] at h2;exact hSt k h1 (by omega)) g hg
   . exact q44 (fun k h1 h2=>hSt k (by omega) (by omega)) hZ' hS g hg
 . exact q51 q84 (fun k h1 h2=>by
     simp only[ubQueueUpdate_len,r0,rS] at h2;exact hSt k (by omega) (by omega)) g hg
def z44 (n stepIdx:ℕ):ℕ:=z59 n+stepIdx*z55 n - (pS n+2)*pW n
def z26 (word:Word) (stepIdx:ℕ) (x:Bits (z41 word.length)):Prop:=
 let n:=word.length;let W:=pW n;let S:=pS n;let N:=toNatWord (word.drop (n / 2))
 let st:=z44 n stepIdx
 z28 word (q52 n) x /\
 (∀ j<S,readBus x (st+j*W) W<=max N 1) /\
 readBus x (st+(S+1)*W) W=stepIdx /\
 (∀ q:Fin (z41 n),z59 n+stepIdx*z55 n<=q.val->x q=0)
def z58 (word:Word) (stepIdx:ℕ) (x:Bits (z41 word.length)):Prop:=
 let n:=word.length;let W:=pW n;let S:=pS n;let N:=toNatWord (word.drop (n / 2))
 let st:=z44 n stepIdx
 Phase2.QueueGood N S (fun j=>readBus x (st+j*W) W) (readBus x (st+S*W) W) stepIdx
noncomputable instance instDecStepQG (word:Word) (stepIdx:ℕ):DecidablePred (z58 word stepIdx):=
 fun _=>Classical.dec _
lemma q14 {word:Word} {stepIdx:ℕ} (hi:stepIdx<pS word.length)
   (x0:Bits (z41 word.length)) (hG0:z26 word stepIdx x0) :
   let n:=word.length;let S:=pS n;let N:=toNatWord (word.drop (n / 2))
   let ψ1:=runQ (toQGateList (z18.gates (z42 n stepIdx)) (q55 hi)) (ket x0)
   (∀ y,ψ1 y≠0->z26 word (stepIdx+1) y) /\
   (1<=N->z58 word stepIdx x0 ->
     probEvent (fun y=>¬ z58 word (stepIdx+1) y) ψ1<=1 / (4*((S:ℝ)))):=by
 classical
 dsimp only
 let n:=word.length;set W:=pW n;set S:=pS n;set N:=toNatWord (word.drop (n / 2))
 have hgn:z41 word.length=z41 n:=rfl
 have hme:z35 word.length=z35 n:=rfl
 have hpw:pW word.length=pW n:=rfl
 have hcm:z77 (pW word.length)=z77 (pW n):=rfl
 have hps:pS word.length=pS n:=rfl
 have hqBn:z59 word.length=z59 n:=rfl
 have hqSn:z55 word.length=z55 n:=rfl
 have hstQ:stepIdx*z55 word.length=stepIdx*z55 n:=rfl
 have hb:=z11 n
 have hWe:pW n=W:=rfl
 have hSe:pS n=S:=rfl
 rw[hWe,hSe] at hb
 have hNlt:N<2 ^ n:=by
   have h1:=q93 (word.drop (n / 2))
   have h2:(word.drop (n / 2)).length<=n:=by simp[n]
   exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
 have hSW:S+2<2 ^ W:=by
   have h1:∀ k,2*k+4<2 ^ (2*k+16):=fun k=>by
     induction k with | zero=>decide | succ k ih=>rw[show 2*(k+1)+16=(2*k+16)+2 by omega,pow_add];omega
   exact h1 n
 have hsm:(stepIdx+1)*z55 n<=S*z55 n:=Nat.mul_le_mul_right _ (by omega)
 rw[add_mul,one_mul] at hsm
 have him:stepIdx*W+W<=S*W:=by
   rw[show stepIdx*W+W=(stepIdx+1)*W by ring];exact Nat.mul_le_mul_right _ (by omega)
 have hS1:(S+1)*W=S*W+W:=by ring
 have hS2:(S+2)*W=S*W+W+W:=by ring
 have hqSW:z55 n=W+pR n*z64 n+updL W n S:=rfl
 set qB:=z59 n+stepIdx*z55 n
 set prevSt:=qB - (S+2)*W
 set X:=prevSt+stepIdx*W
 set tail:=prevSt+S*W
 set iBus:=prevSt+(S+1)*W
 set updB:=qB+W+pR n*z64 n
 set uBus:=updB - W
 have hqB_end:qB+z55 n<=gZ' n:=by dsimp[qB,gZ',z35,z86];rw[hSe];omega
 have hZ'le:gZ' n<=z41 n:=by dsimp[z41,gZ'];omega
 have hEndEq:updB+updL W n S=z59 n+(stepIdx+1)*z55 n:=by
   dsimp[updB,qB];rw[add_mul,one_mul];omega
 have hStNext:updB+updL W n S - (S+2)*W=z44 n (stepIdx+1):=by
   rw[hEndEq];rfl
 have hP_upd:z68 [updB,n,gZ0 n,gZ1 n,W,S,z69 n,z79 n,gTwo n,prevSt,X,tail,iBus,uBus]:=by
   simp[z68,B,updB,uBus,iBus,tail,X,prevSt,qB];omega
 have hsplit:runQ (toQGateList (z18.gates (z42 n stepIdx)) (q55 hi)) (ket x0) =
     runQ (toQGateList ((qUBlock q84).gates [updB,n,gZ0 n,gZ1 n,W,S,z69 n,z79 n,gTwo n,prevSt,X,tail,iBus,uBus])
           (q83 q84 hP_upd (by simp only[ubQueueUpdate_len,r0,rS];omega)))
       (runQ (toQGateList (z27.gates [qB,n,gZ0 n,gZ1 n,gSB n,gZ' n,z69 n,z79 n,gK n,gQ n,X])
             (q78 (by dsimp[z41,gSB];omega) (by dsimp[gSB,gZ'];omega)
               (by omega) (by omega) (by omega) (by omega) (by omega)
               (by omega) (by omega) (by omega)))
         (runQ (toQGateList ((qUBlock ubConst0Bus).gates [qB,gZ1 n,W])
               (q83 ubConst0Bus (by simp[T];omega) (by simp only[ubConst0Bus_len,r0,rS];omega)))
           (ket x0))):=by
   have hraw:z18.gates (z42 n stepIdx) =
       ((qUBlock ubConst0Bus).gates [qB,gZ1 n,W] ++
        z27.gates [qB,n,gZ0 n,gZ1 n,gSB n,gZ' n,z69 n,z79 n,gK n,gQ n,X]) ++
       (qUBlock q84).gates [updB,n,gZ0 n,gZ1 n,W,S,z69 n,z79 n,gTwo n,prevSt,X,tail,iBus,uBus]:=by
     dsimp only[z18,z42,qSeq,QBlock.comp,qB,prevSt,X,tail,iBus,updB,uBus,W,S]
     simp only[nA,nS,nM,nK,vgQBase,vW,vS,vR,vQStepW,vTrialW,r0,rS]
   rw[z67 hraw (q55 hi) (hraw ▸ q55 hi),z17 _ _ _ _
     (q83 ubConst0Bus (by simp[T];omega) (by simp only[ubConst0Bus_len,r0,rS];omega))
     (q78 (by dsimp[z41,gSB];omega) (by dsimp[gSB,gZ'];omega)
       (by omega) (by omega) (by omega) (by omega) (by omega)
       (by omega) (by omega) (by omega))
     (q83 q84 hP_upd (by simp only[ubQueueUpdate_len,r0,rS];omega)),
     runQ_append,runQ_append]
 rw[hsplit]
 obtain⟨x1,hx1_run,hx1_out,hx1_sat⟩:=z12 (w:=z41 n) ubConst0Bus
   (b:=qB) (rest:=[gZ1 n,W]) (by simp[T];omega)
   (by simp only[ubConst0Bus_len,r0,rS];omega) _ x0
   (fun q h1 _=>hG0.2.2.2 q h1)
 simp only[ubConst0Bus_len,r0,rS] at hx1_out
 rw[hx1_run]
 have hx1_lt:∀ q:Fin (z41 n),q.val<qB->x1 q=x0 q:=fun q hq=>hx1_out q (Or.inl hq)
 have hx1_hdr:z28 word (q52 n) x1:=hG0.1.of_agree fun q hq=>hx1_lt q (by dsimp[qB];omega)
 have hx1_clean:∀ q:Fin (z41 n),qB+W<=q.val->x1 q=0:=fun q hq=>by
   rw[hx1_out q (Or.inr hq)];exact hG0.2.2.2 q (by omega)
 have hx1_u0:readBus x1 qB W=0:=ubConst0Bus_sat (by rw[liftBits_lt x1 (by omega)];exact hx1_hdr.z1) hx1_sat.val
 have hx1_slot:∀ j<S,readBus x1 (prevSt+j*W) W=readBus x0 (prevSt+j*W) W:=fun j hj=>by
   have:j*W+W<=S*W:=by rw[show j*W+W=(j+1)*W by ring];exact Nat.mul_le_mul_right _ (by omega)
   exact q85 (by dsimp[prevSt,qB];omega) fun q _ h2=>hx1_lt q (by dsimp[prevSt,qB] at h2 ⊢;omega)
 have hx1_X:readBus x1 X W=readBus x0 X W:=hx1_slot stepIdx hi
 have hx1_Xbd:readBus x1 X W<=max N 1:=by rw[hx1_X];exact hG0.2.1 stepIdx hi
 have h2X:2*readBus x1 X W<=2 ^ W:=by
   have:2 ^ (n+2)<=2 ^ W:=Nat.pow_le_pow_right (by decide) (by dsimp[W,pW];omega)
   have:2 ^ (n+2)=4*2 ^ n:=by rw[pow_add];ring
   omega
 have hv_rt:QValid (z41 n) (z27.gates [qB,n,gZ0 n,gZ1 n,gSB n,gZ' n,z69 n,z79 n,gK n,gQ n,X]):=
   q78 (by dsimp[z41,gSB];omega) (by dsimp[gSB,gZ'];omega)
     (by omega) (by omega) (by omega) (by omega) (by omega)
     (by omega) (by omega) (by omega)
 have ⟨hRT_supp,hRT_fail⟩:=q7
   (w:=z41 n) (qB:=qB) (n:=n) (z0:=gZ0 n) (z1:=gZ1 n) (sB:=gSB n) (z':=gZ' n)
   (zeroBus:=z69 n) (oneBus:=z79 n) (kBus:=gK n) (qBus:=gQ n) (X:=X)
   (by dsimp[z41,gSB];omega) (by dsimp[gSB,gZ'];omega)
   (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) (by omega) hv_rt x1
   hx1_hdr.z0 hx1_hdr.z1 hx1_hdr.zeroB hx1_hdr.oneB hx1_hdr.kB hx1_hdr.qB h2X hx1_u0 hx1_clean
 let ψ2:=runQ (toQGateList (z27.gates [qB,n,gZ0 n,gZ1 n,gSB n,gZ' n,z69 n,z79 n,gK n,gQ n,X]) hv_rt) (ket x1)
 have huBusE:uBus=qB+pR n*z64 n:=by dsimp[uBus,updB];omega
 have hUpdSpec:∀(u y:Bits (z41 n)),ψ2 u≠0 ->
     (∀ q:Fin (z41 n),q.val<updB\/updB+updL W n S<=q.val->y q=u q) ->
     HB (liftBits y) updB (q84.code [updB,n,gZ0 n,gZ1 n,W,S,z69 n,z79 n,gTwo n,prevSt,X,tail,iBus,uBus]) ->
     z26 word (stepIdx+1) y /\
     (1<=N->z58 word stepIdx x0 ->
       (readBus x0 tail W<=stepIdx\/readBus x0 X W<=1\/(readBus x0 X W).Prime \/
        (2 ∣ readBus x0 X W/\2<readBus x0 X W) \/
        (∃ r e,2<=r/\2<=e/\r ^ e=readBus x0 X W)\/0<readBus u uBus W) ->
       z58 word (stepIdx+1) y):=by
   intro u y hu hy_out hy_sat
   have ⟨hu_lt,hu_cl,hu_snd⟩:=hRT_supp u hu
   have hy_qB:∀ q:Fin (z41 n),q.val<qB->y q=x0 q:=fun q hq=>
     (hy_out q (Or.inl (by dsimp[updB];omega))).trans ((hu_lt q (by omega)).trans (hx1_lt q hq))
   have hy_hdr:z28 word (q52 n) y:=hG0.1.of_agree fun q hq=>hy_qB q (by omega)
   have hy_bus0:∀ a0,a0+W<=qB->readBus y a0 W=readBus x0 a0 W:=fun a0 ha0=>
     q85 (by omega) fun q _ h2=>hy_qB q (by omega)
   have hy_u:readBus y uBus W=readBus u uBus W:=
     q85 (by omega) fun q _ h2=>hy_out q (Or.inl (by dsimp[uBus] at h2;omega))
   have hsat:=q38 (b:=updB) (n:=n) (z0:=gZ0 n) (z1:=gZ1 n) (W:=W) (S:=S)
     (zeroBus:=z69 n) (oneBus:=z79 n) (twoBus:=gTwo n) (prevSt:=prevSt) (X:=X) (tail:=tail)
     (iBus:=iBus) (u:=uBus) (N:=N)
     (by rw[liftBits_lt y (by omega)];exact hy_hdr.z0)
     (by rw[liftBits_lt y (by omega)];exact hy_hdr.z1)
     (by dsimp[W,pW];omega) hSW hy_hdr.oneB hy_hdr.twoB hNlt
     (fun j hj=>by
       have:j*W+W<=S*W:=by rw[show j*W+W=(j+1)*W by ring];exact Nat.mul_le_mul_right _ (by omega)
       change readBus y (prevSt+j*W) W<=max N 1;rw[hy_bus0 _ (by omega)];exact hG0.2.1 j hj)
     (by change readBus y X W<=max N 1;rw[hy_bus0 X (by omega)];exact hG0.2.1 stepIdx hi)
     (by change readBus y uBus W=0\/(1<readBus y uBus W/\readBus y uBus W<readBus y X W/\readBus y uBus W ∣ readBus y X W)
         rw[hy_u,huBusE,hy_bus0 X (by omega),← hx1_X];exact hu_snd)
     hy_sat
   dsimp only at hsat
   rw[hStNext] at hsat
   have hy_i:V (liftBits y) W iBus=stepIdx:=by
     change readBus y iBus W=stepIdx;rw[hy_bus0 iBus (by omega)];exact hG0.2.2.1
   have hy_i':readBus y (z44 n (stepIdx+1)+(S+1)*W) W=stepIdx+1:=by
     change V (liftBits y) W (z44 n (stepIdx+1)+(S+1)*W)=_
     rw[hsat.2.1,hy_i,Nat.mod_eq_of_lt (by omega)]
   have hy_cl:∀ q:Fin (z41 n),z59 n+(stepIdx+1)*z55 n<=q.val->y q=0:=fun q hq=>by
     rw[hy_out q (Or.inr (by rw[hEndEq];exact hq))];exact hu_cl q (by dsimp[updB] at hEndEq;omega)
   refine⟨⟨hy_hdr,hsat.1,hy_i',hy_cl⟩,fun hN1 hQG hCase=>?_⟩
   have hprevS:∀ j<S,V (liftBits y) W (prevSt+j*W)=readBus x0 (z44 n stepIdx+j*W) W:=fun j hj=>by
     have:j*W+W<=S*W:=by rw[show j*W+W=(j+1)*W by ring];exact Nat.mul_le_mul_right _ (by omega)
     exact hy_bus0 _ (by omega)
   have hQG_y:Phase2.QueueGood N S (fun j=>V (liftBits y) W (prevSt+j*W)) (V (liftBits y) W tail) stepIdx:=by
     have htE:V (liftBits y) W tail=readBus x0 (z44 n stepIdx+S*W) W:=hy_bus0 tail (by omega)
     rw[htE]
     obtain⟨a1,a2,a3,a4,a5,a6⟩:=hQG
     have htS:readBus x0 (z44 n stepIdx+S*W) W<=S:=a2
     refine⟨a1,a2,fun j hj=>by dsimp only;rw[hprevS j (by omega)];exact a3 j hj,
       fun p hp hpd=>by obtain⟨j,hj,hjp⟩:=a4 p hp hpd;exact⟨j,hj,by dsimp only;rwa[hprevS j (by omega)]⟩,
       by rw[Finset.sum_congr rfl fun j hj=>congrArg Phase2.qBudget (hprevS j (by have:=(Finset.mem_Ico.mp hj).2;omega))];exact a5,
       fun j hj h2 hnp p hp hpd=>by
         dsimp only at h2 hnp hpd
         rw[hprevS j (by omega)] at h2 hnp hpd
         obtain⟨m,hm1,hm2,hmp⟩:=a6 j hj h2 hnp p hp hpd
         exact⟨m,hm1,hm2,by dsimp only;rwa[hprevS m (by omega)]⟩⟩
   have hres:=hsat.2.2 hN1 (by rw[hy_i];exact hi)
     (by rw[hy_i])
     (by rw[hy_i];exact hQG_y)
   rw[hy_i] at hres
   refine hres ?_
   change readBus y tail W<=stepIdx\/readBus y X W<=1\/(readBus y X W).Prime \/
     (2 ∣ readBus y X W/\2<readBus y X W)\/(∃ r e,2<=r/\2<=e/\r ^ e=readBus y X W)\/0<readBus y uBus W
   rw[hy_bus0 tail (by omega),hy_bus0 X (by omega),hy_u]
   exact hCase
 have hUpdFit:updB+q84.len [updB,n,gZ0 n,gZ1 n,W,S,z69 n,z79 n,gTwo n,prevSt,X,tail,iBus,uBus]<=z41 n:=by
   simp only[ubQueueUpdate_len,r0,rS];dsimp[z41,gZ'] at hqB_end ⊢;omega
 have hClUpd:∀ u:Bits (z41 n),ψ2 u≠0->∀ q:Fin (z41 n),
     updB<=q.val->q.val<updB+q84.len [updB,n,gZ0 n,gZ1 n,W,S,z69 n,z79 n,gTwo n,prevSt,X,tail,iBus,uBus]->u q=0:=
   fun u hu q h1 _=>(hRT_supp u hu).2.1 q (by dsimp[updB] at h1;omega)
 refine⟨fun y hy=>?_,fun hN1 hQG=>?_⟩
 . obtain⟨u,hu,hy_out,hy_sat⟩:=q94 q84 hP_upd hUpdFit _ ψ2 hClUpd y hy
   simp only[ubQueueUpdate_len,r0,rS] at hy_out
   exact (hUpdSpec u y hu hy_out hy_sat).1
 ·
   by_cases hDet:readBus x0 tail W<=stepIdx\/readBus x0 X W<=1\/(readBus x0 X W).Prime \/
       (2 ∣ readBus x0 X W/\2<readBus x0 X W)\/(∃ r e,2<=r/\2<=e/\r ^ e=readBus x0 X W)
   . have hV_upd:=q83 q84 hP_upd hUpdFit
     have h0:probEvent (fun y=>¬ z58 word (stepIdx+1) y)
         (runQ (toQGateList ((qUBlock q84).gates [updB,n,gZ0 n,gZ1 n,W,S,z69 n,z79 n,gTwo n,prevSt,X,tail,iBus,uBus]) hV_upd) ψ2)=0:=
       q12 _ fun y hy=>by
         obtain⟨u,hu,hy_out,hy_sat⟩:=q94 q84 hP_upd hUpdFit hV_upd ψ2 hClUpd y hy
         simp only[ubQueueUpdate_len,r0,rS] at hy_out
         have hCase:readBus x0 tail W<=stepIdx\/readBus x0 X W<=1\/(readBus x0 X W).Prime \/
             (2 ∣ readBus x0 X W/\2<readBus x0 X W)\/(∃ r e,2<=r/\2<=e/\r ^ e=readBus x0 X W)\/0<readBus u uBus W:=by
           rcases hDet with h | h | h | h | h
           . exact Or.inl h
           . exact Or.inr (Or.inl h)
           . exact Or.inr (Or.inr (Or.inl h))
           . exact Or.inr (Or.inr (Or.inr (Or.inl h)))
           . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
         exact not_not.mpr ((hUpdSpec u y hu hy_out hy_sat).2 hN1 hQG hCase)
     rw[h0];positivity
   . push Not at hDet
     have hX2:2<=readBus x0 X W:=by omega
     have hsplitX:=Phase2.prime_power_or_even_or_split (readBus x0 X W) hX2 hDet.2.2.1
     rcases hsplitX with hEv | ⟨p,e,hp,he,_,hpe⟩ | ⟨hXodd,_,A,B,hA,hB,hABc,hABe⟩
     . have:=hDet.2.2.2.1 hEv.1;omega
     . exact absurd hpe (hDet.2.2.2.2 p e hp.two_le he)
     . have hXlt:readBus x1 X W<2 ^ n:=by
         rw[hx1_X]
         have:readBus x0 X W<=max N 1:=hG0.2.1 stepIdx hi
         rcases le_or_gt N 1 with hN1' | hN2'
         . rw[max_eq_right hN1'] at this;omega
         . rw[max_eq_left (by omega)] at this;omega
       have hF:=hRT_fail hXlt (by rw[hx1_X];exact hXodd) ⟨A,B,hA,hB,hABc,by rw[hx1_X];exact hABe⟩
       refine le_trans (q62 q84 hP_upd hUpdFit _ ψ2 _ _ hClUpd fun u y hu hy_out hy_sat hnot=>?_) hF
       simp only[ubQueueUpdate_len,r0,rS] at hy_out
       by_contra hne0
       have hpos:0<readBus u uBus W:=by rw[huBusE];exact Nat.pos_of_ne_zero hne0
       exact hnot ((hUpdSpec u y hu hy_out hy_sat).2 hN1 hQG (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpos))))))
def z23:QBlock:=
 let arg:=a11 v0 (lf v0) (egZ0 (lf v0)) (egZ1 (lf v0)) (egSB (lf v0)) (egZ' (lf v0))
   (egZero (lf v0)) (egOne (lf v0)) (egTwo (lf v0)) (egK (lf v0)) (egQ (lf v0))
 qIter (eS v0).val (z45 v0).val (eS v0).ok (z45 v0).ok (z18.comp arg.fn arg.ok)
   (fun v _ _=>by dsimp only[QBlock.comp];rw[q75];rfl)
lemma q29 (n:ℕ) :
   z23.gates [n]=(List.range (pS n)).flatMap (fun i=>z18.gates (z42 n i)):=by
 dsimp only[z23,qIter,QBlock.comp,z42]
 simp only[vgZ0,vgZ1,vgSB,vgZ',vgZero,vgOne,vgTwo,vgK,vgQ,vS,r0,List.tail_cons]
lemma q61 (n:ℕ):QValid (z41 n) (z23.gates [n]):=by
 rw[q29]
 intro g hg
 obtain⟨i,hi,hgi⟩:=List.mem_flatMap.mp hg
 exact q55 (List.mem_range.mp hi) g hgi
def z16:QBlock:=
 let hdrA:=a7 (egHdr v0) v0 (egZ0 v0) (eW v0) (eL v0) (eK v0) (eSm1 v0)
 let fvA:=a8 (egFvB v0) (egZ0 v0) (egZ1 v0) (eW v0) (eS v0) (egM v0) (egN v0) (egFvB v0 - (eS v0+2)*eW v0)
 qSeq (qSeq ((qUBlock z37).comp hdrA.fn hdrA.ok) z23)
      ((qUBlock ubFinalVerify).comp fvA.fn fvA.ok)
lemma gFv_pre (n:ℕ) :
   P2 [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n] /\
   1<=pW n/\B 5 3 [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n] /\
   B 6 3 [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n] /\
   (z86 n - (pS n+2)*pW n)+pS n*pW n<=z86 n:=by
 have hb:=z11 n
 have hS1:(pS n+1)*pW n=pS n*pW n+pW n:=by ring
 have hS2:(pS n+2)*pW n=pS n*pW n+pW n+pW n:=by ring
 have hW1:1<=pW n:=by dsimp[pW];omega
 simp only[P2,T,B,z86,r0,rS]
 omega
lemma q53 (n:ℕ):QValid (n+gAnc n) (z16.gates [n]):=by
 rw[z15]
 dsimp only[z16,qSeq,QBlock.comp]
 simp only[nA,nS,nM,nK,vgHdr,vgZ0,vgZ1,vgFvB,vgM,vgN,vW,vL,vK,vSm1,vS,r0]
 intro g hg
 rcases List.mem_append.mp hg with hg | hg
 . rcases List.mem_append.mp hg with hg | hg
   . exact q83 z37 (by simp[z85,gZ0])
       (by simp only[ubHeader_len,rS];dsimp[z41,z35,z86,z59];omega) g hg
   . exact q61 n g hg
 . exact q83 ubFinalVerify (gFv_pre n)
     (by simp only[ubFinalVerify_len,rS];dsimp[z41,z35];omega) g hg
def z38:∀ n,Program QGate n:=
 z16.toProgram (fun v=>gAnc (R 0 v)) (fun v=>z82 (R 0 v)) z46 q53
theorem q48:Uniform z38 (fun {w}=>QGate.code (w:=w)):=
 z16.toProgram_uniform (egAnc v0).ok (egOut v0).ok z46 q53
theorem q43:PolySize z38:=
 z16.toProgram_polySize (egAnc v0).ok (egOut v0).ok z46 q53
set_option maxHeartbeats 600000 in
lemma q73 (word:Word) :
   let n:=word.length
   let hV_hdr:QValid (z41 n) ((qUBlock z37).gates [z85 n,n,gZ0 n,pW n,pL n,pK n,z83 n]):=
     q83 z37 (by simp[z85,gZ0])
       (by simp only[ubHeader_len,rS];dsimp[z41,z35,z86,z59];omega)
   let xInit:Bits (z41 n):=cast (by rw[z15]) (initial word (gAnc n))
   ∃ xH:Bits (z41 n),
     runQ (toQGateList ((qUBlock z37).gates [z85 n,n,gZ0 n,pW n,pL n,pK n,z83 n]) hV_hdr) (ket xInit)=ket xH /\
     z26 word 0 xH /\
     (1<=toNatWord (word.drop (n / 2))->z58 word 0 xH):=by
 let n:=word.length;let W:=pW n;let S:=pS n;let Sm1:=z83 n;let N:=toNatWord (word.drop (n / 2))
 have hb:=z11 n
 have hQBt:=q52 n
 have hgz1:gZ1 word.length=gZ1 n:=rfl
 have hn_eq:word.length=n:=rfl
 have hgZ0:gZ0 n=n:=rfl
 have hgQB:z59 word.length=z59 n:=rfl
 have hgQB_eq:z85 n+hdrL (pW n) (pK n) (z83 n)=z59 n:=rfl
 have hV_hdr:QValid (z41 n) ((qUBlock z37).gates [z85 n,n,gZ0 n,pW n,pL n,pK n,z83 n]):=
   q83 z37 (by simp[z85,gZ0])
     (by simp only[ubHeader_len,rS];dsimp[z41,z35,z86,z59];omega)
 have hxInit_at:∀ q:Fin (z41 n),
     (cast (by rw[z15]) (initial word (gAnc n)):Bits (z41 n)) q =
       if h:q.val<n then (if word[q.val] then 1 else 0) else 0:=fun q=>by
   rw[q63 (z15 n)];rfl
 obtain⟨xH,hxH_run,hxH_out,hxH_sat⟩:=z12 (w:=z41 n) z37
   (b:=z85 n) (rest:=[n,gZ0 n,pW n,pL n,pK n,z83 n]) (by simp only[r0,rS,z85,gZ0];omega)
   (by simp only[ubHeader_len,rS];dsimp[z41,z35,z86,z59];omega) hV_hdr
   (cast (by rw[z15]) (initial word (gAnc n)))
   (fun q h1 _=>by rw[hxInit_at q,dite_eq_right (by dsimp[z85] at h1;omega)])
 simp only[ubHeader_len,r0,rS] at hxH_out
 have hxH_z0:xH ⟨gZ0 n,by omega⟩=0:=by
   rw[hxH_out ⟨gZ0 n,by omega⟩ (Or.inl (by dsimp[gZ0,z85];omega)),hxInit_at,dite_eq_right (by dsimp[gZ0];omega)]
 have hxH_in:∀ i (hi:i<n),liftBits xH i=if word[i]'hi then 1 else 0:=fun i hi=>by
   rw[liftBits_lt xH (by omega),hxH_out ⟨i,by omega⟩ (Or.inl (by dsimp[z85];omega)),
       hxInit_at,dite_eq_left hi]
 have hsat:=q90 (b:=z85 n) (n:=n) (z0:=gZ0 n) (W:=pW n) (L:=pL n) (K:=pK n) (Sm1:=z83 n)
   (word:=word)
   (by rw[liftBits_lt xH (by omega)];exact hxH_z0)
   (by dsimp[pW];omega) (by dsimp[pW,pL];omega) (by have:=z34 n;omega)
   rfl hxH_in hxH_sat.val
 dsimp only at hsat
 have hSt0:z85 n+hdrL (pW n) (pK n) (z83 n) - (z83 n+3)*pW n=z44 n 0:=by
   dsimp[z44,z59,pS,z83];ring_nf
 rw[hSt0] at hsat
 have hHdrOk:z28 word (q52 n) xH:=
   ⟨hxH_z0,by rw[← liftBits_lt xH (by omega)];exact hsat.1,
    hsat.2.1,hsat.2.2.1,hsat.2.2.2.1,hsat.2.2.2.2.1,hsat.2.2.2.2.2.1,
    hsat.2.2.2.2.2.2.1,hsat.2.2.2.2.2.2.2.1⟩
 have hSlots:∀ j<S,readBus xH (z44 n 0+j*W) W=if j=0 then N else 1:=fun j hj=>by
   by_cases hj0:j=0
   . subst hj0;simp only[zero_mul,add_zero,↓reduceIte];exact hsat.2.2.2.2.2.2.2.2.1
   . simp only[hj0,↓reduceIte]
     exact hsat.2.2.2.2.2.2.2.2.2.1 j (by omega) (by dsimp[S,pS,z83] at hj ⊢;omega)
 refine⟨xH,hxH_run,⟨hHdrOk,fun j hj=>?_,?_,fun q hq=>?_⟩,fun hN1=>?_⟩
 . change readBus xH (z44 n 0+j*W) W<=max N 1
   rw[hSlots j hj];split_ifs <;> omega
 . have h1:=hsat.2.2.2.2.2.2.2.2.2.2.2
   rw[show z83 n+2=S+1 from rfl] at h1
   exact h1
 . rw[hxH_out q (Or.inr (by rw[hgQB_eq];dsimp only[n] at hq ⊢;omega)),hxInit_at,dite_eq_right (by dsimp only[n] at hq ⊢;omega)]
 . have hNlt:N<2 ^ n:=lt_of_lt_of_le (q93 _) (Nat.pow_le_pow_right (by decide) (by simp[n]))
   have hq0:=Phase2.queue_init_good hN1 hNlt
   have ht1:readBus xH (z44 n 0+S*W) W=1:=by
     have h1:=hsat.2.2.2.2.2.2.2.2.2.2.1
     rw[show z83 n+1=S from rfl] at h1
     exact h1
   change Phase2.QueueGood N S (fun j=>readBus xH (z44 n 0+j*W) W) (readBus xH (z44 n 0+S*W) W) 0
   rw[ht1]
   obtain⟨a1,a2,a3,a4,a5,a6⟩:=hq0
   refine⟨a1,a2,fun j hj=>by dsimp only;rw[hSlots j (by dsimp[S,pS];omega)];exact a3 j hj,
     fun p hp hpd=>by obtain⟨j,hj,hjp⟩:=a4 p hp hpd;exact⟨j,hj,by dsimp only;rwa[hSlots j (by dsimp[S,pS];omega)]⟩,
     by rw[Finset.sum_congr rfl fun j hj=>congrArg Phase2.qBudget (hSlots j (by have:=(Finset.mem_Ico.mp hj).2;dsimp[S,pS];omega))];exact a5,
     fun j hj=>by omega⟩
set_option maxHeartbeats 600000 in
lemma q74 (word:Word) :
   let n:=word.length;let S:=pS n;let N:=toNatWord (word.drop (n / 2))
   let hV_hdr:QValid (z41 n) ((qUBlock z37).gates [z85 n,n,gZ0 n,pW n,pL n,pK n,z83 n]):=
     q83 z37 (by simp[z85,gZ0])
       (by simp only[ubHeader_len,rS];dsimp[z41,z35,z86,z59];omega)
   let hV_all:QValid (z41 n) (z23.gates [n]):=q61 n
   let xInit:Bits (z41 n):=cast (by rw[z15]) (initial word (gAnc n))
   let ψS:=runQ (toQGateList (z23.gates [n]) hV_all)
     (runQ (toQGateList ((qUBlock z37).gates [z85 n,n,gZ0 n,pW n,pL n,pK n,z83 n]) hV_hdr) (ket xInit))
   (∀ y,ψS y≠0->z26 word S y) /\
   (1<=N->probEvent (fun y=>¬ z58 word S y) ψS<=(1:ℝ) / 4):=by
 classical
 let n:=word.length;set S:=pS n;set N:=toNatWord (word.drop (n / 2))
 have h_e1:gZ' word.length=gZ' n:=rfl
 have h_e2:gSB word.length=gSB n:=rfl
 have h_e3:z59 word.length=z59 n:=rfl
 have h_e4:z55 word.length=z55 n:=rfl
 have h_e5:pW word.length=pW n:=rfl
 have h_e6:z41 word.length=z41 n:=rfl
 have h_e7:z77 (pW word.length)=z77 (pW n):=rfl
 have h_e8:z35 word.length=z35 n:=rfl
 have h_e9:pS n*z55 n=S*z55 n:=rfl
 obtain⟨xH,hxH_run,hxH_good,hxH_qg⟩:=q73 word
 dsimp only
 rw[hxH_run]
 let prefRaw:ℕ->List RawQGate:=fun m=>(List.range m).flatMap (fun i=>z18.gates (z42 word.length i))
 have hPrefV:∀ m ≤ S,QValid (z41 n) (prefRaw m):=fun m hm g hg=>by
   obtain⟨i,hi,hgi⟩:=List.mem_flatMap.mp hg
   exact q55 (n:=word.length) (stepIdx:=i) (by have:=List.mem_range.mp hi;dsimp[S,n] at hm;omega) g hgi
 have hInd:∀ m (hm:m<=S),
     let ψm:=runQ (toQGateList (prefRaw m) (hPrefV m hm)) (ket xH)
     (∀ y,ψm y≠0->z26 word m y) /\
     (1<=N->probEvent (fun y=>¬ z58 word m y) ψm<=(m:ℝ)*(1 / (4*(S:ℝ)))):=by
   intro m
   induction m with
   | zero=>
     intro _
     simp only[prefRaw,List.range_zero,List.flatMap_nil,toQGateList,runQ_nil,Nat.cast_zero,zero_mul]
     refine⟨fun y hy=>by have:y=xH:=(by by_contra hne;simp[ket,hne] at hy);exact this ▸ hxH_good,
             fun hN1=>by rw[pe_ket,ite_eq_right (not_not.mpr (hxH_qg hN1))]⟩
   | succ m ih=>
     intro hm
     have ⟨hGoodM,hFailM⟩:=ih (by omega)
     have heq:prefRaw (m+1)=prefRaw m ++ z18.gates (z42 word.length m):=by simp[prefRaw,List.range_succ]
     have hv':QValid (z41 n) (prefRaw m ++ z18.gates (z42 word.length m)):=heq ▸ hPrefV (m+1) hm
     have hVstep:=q55 (n:=word.length) (stepIdx:=m) (by dsimp[S,n] at hm;omega)
     dsimp only
     rw[z67 heq _ hv',z22,runQ_append,
         z31 (prefRaw m) _ (hPrefV m (by omega)),
         z31 (z18.gates (z42 word.length m)) _ hVstep]
     set ψm:=runQ (toQGateList (prefRaw m) (hPrefV m (by omega))) (ket xH)
     refine⟨fun y hy=>?_,fun hN1=>?_⟩
     . obtain⟨x,hx,hxy⟩:=runQ_support _ ψm y hy
       exact (q14 (word:=word) (stepIdx:=m) (by dsimp[S,n] at hm;omega) x (hGoodM x hx)).1 y hxy
     . let Act:Fin (z41 n)->Prop:=fun q=>
         (z59 n+m*z55 n<=q.val/\q.val<z59 n+(m+1)*z55 n) \/
         (gZ' n<=q.val/\q.val<gSB n+z77 (pW n))
       have hsm:(m+1)*z55 n<=S*z55 n:=Nat.mul_le_mul_right _ hm
       have hmo:m*z55 n<=(m+1)*z55 n:=Nat.mul_le_mul_right _ (by omega)
       have hmQ:m*z55 word.length=m*z55 n:=rfl
       have hClean:CleanAct Act (toQGateList (z18.gates (z42 word.length m)) hVstep) ψm:=
         ⟨q50 (fun k=>(z59 n+m*z55 n<=k/\k<z59 n+(m+1)*z55 n) \/
               (gZ' n<=k/\k<gSB n+z77 (pW n))) _ _
             (q23 (fun k h1 h2=>Or.inl ⟨h1,h2⟩)
               (fun k h1 h2=>Or.inr ⟨h1,by dsimp[gSB,gZ'] at h1 h2 ⊢;omega⟩)
               (fun k h1 h2=>Or.inr ⟨by dsimp[gSB,gZ'] at h1 h2 ⊢;omega,h2⟩)),
          fun x hx q hq=>(hGoodM x hx).2.2.2 q (by dsimp[Act,gZ',z35,z86] at hq;omega)⟩
       rw[bd_prob _ Act _ ψm hClean]
       have hpt:∀ x:Bits (z41 n),
           Complex.normSq (ψm x)*probEvent (fun y=>¬ z58 word (m+1) y)
             (runQ (toQGateList (z18.gates (z42 word.length m)) hVstep) (ket x)) <=
           (if ¬ z58 word m x then Complex.normSq (ψm x) else 0) +
           Complex.normSq (ψm x)*(1 / (4*(S:ℝ))):=fun x=>by
         by_cases hx:ψm x=0
         . simp[hx]
         . by_cases hqg:z58 word m x
           . simp only[hqg,not_true_eq_false,↓reduceIte,zero_add]
             exact mul_le_mul_of_nonneg_left ((q14 (word:=word) (stepIdx:=m) (by dsimp[S,n] at hm;omega) x (hGoodM x hx)).2 hN1 hqg) (Complex.normSq_nonneg _)
           . simp only[hqg,not_false_eq_true,↓reduceIte]
             have h1:=mul_le_mul_of_nonneg_left
               (q57 (fun y=>¬ z58 word (m+1) y) (toQGateList (z18.gates (z42 word.length m)) hVstep) x)
               (Complex.normSq_nonneg (ψm x))
             have h2:0<=Complex.normSq (ψm x)*(1 / (4*(S:ℝ))):=
               mul_nonneg (Complex.normSq_nonneg _) (by positivity)
             linarith
       have hmass:∑ x:Bits (z41 n),Complex.normSq (ψm x)=1:=by
         rw[runQ_mass];classical simp[ket,apply_ite Complex.normSq]
       calc ∑ x:Bits (z41 n),Complex.normSq (ψm x)*probEvent (fun y=>¬ z58 word (m+1) y) _
           <= ∑ x:Bits (z41 n),((if ¬ z58 word m x then Complex.normSq (ψm x) else 0) +
               Complex.normSq (ψm x)*(1 / (4*(S:ℝ)))):=Finset.sum_le_sum fun x _=>hpt x
         _=probEvent (fun x=>¬ z58 word m x) ψm+(∑ x,Complex.normSq (ψm x))*(1 / (4*(S:ℝ))):=by
             rw[Finset.sum_add_distrib,← Finset.sum_mul];rfl
         _<=(m:ℝ)*(1 / (4*(S:ℝ)))+1*(1 / (4*(S:ℝ))):=by rw[hmass];linarith [hFailM hN1]
         _=((m+1:ℕ):ℝ)*(1 / (4*(S:ℝ))):=by push_cast;ring
 have hEqAll:z23.gates [word.length]=prefRaw S:=q29 word.length
 have ⟨hGoodS,hFailS⟩:=hInd S le_rfl
 rw[z67 hEqAll (q61 word.length) (hPrefV S le_rfl)]
 refine⟨hGoodS,fun hN1=>le_trans (hFailS hN1) ?_⟩
 have hSpos:(0:ℝ)<(S:ℝ):=by dsimp[S,pS];positivity
 rw[show (S:ℝ)*(1 / (4*(S:ℝ)))=1 / 4 by field_simp]
lemma q15 (word:Word) :
   let M:=toNatWord (word.take (word.length / 2))
   let N:=toNatWord (word.drop (word.length / 2))
   ((∃ d:ℕ,1<d/\d<=M/\d ∣ N)->(3:ℝ) / 4<=acceptance z38 word) /\
   (¬ (∃ d:ℕ,1<d/\d<=M/\d ∣ N)->acceptance z38 word=0):=by
 classical
 let n:=word.length
 set M:=toNatWord (word.take (n / 2));set N:=toNatWord (word.drop (n / 2))
 have hb:=z11 n
 have hQBt:=q52 n
 have hFv_le:z86 n<=z41 n:=by dsimp[z41,z35];omega
 have hQBw:z59 word.length=z59 n:=rfl
 have hW2:2<=pW n:=by dsimp[pW];omega
 have hfvA:=gFv_pre n
 have hAccEq:acceptance z38 word =
     probEvent (fun y:Bits (z41 n)=>y ⟨z82 n,by dsimp[z82,z41,z35,fvL,pW];omega⟩=1)
       (runQ (toQGateList (z16.gates [word.length]) (by rw[← z15 word.length];exact q53 word.length))
         (ket (cast (by rw[z15 word.length]) (initial word (gAnc word.length))))):=by
   unfold acceptance z38 QBlock.toProgram
   simp only[r0]
   exact q42 (z15 word.length) (z82 word.length) (z46 word.length) _ (z16.gates [word.length]) (q53 word.length) _ (initial word (gAnc word.length))
 rw[hAccEq]
 have hV_hdr:QValid (z41 word.length) ((qUBlock z37).gates [z85 word.length,word.length,gZ0 word.length,pW word.length,pL word.length,pK word.length,z83 word.length]):=
   q83 z37 (by simp[z85,gZ0])
     (by simp only[ubHeader_len,rS];dsimp[z41,z35,z86,z59];omega)
 have hV_all:QValid (z41 word.length) (z23.gates [word.length]):=q61 word.length
 have hFvFit:z86 n+ubFinalVerify.len [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]<=z41 n:=by
   simp only[ubFinalVerify_len,r0,rS];dsimp[z41,z35];omega
 have hV_fv:QValid (z41 n) ((qUBlock ubFinalVerify).gates [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]):=
   q83 ubFinalVerify hfvA hFvFit
 let ψS:=runQ (toQGateList (z23.gates [word.length]) hV_all)
   (runQ (toQGateList ((qUBlock z37).gates [z85 word.length,word.length,gZ0 word.length,pW word.length,pL word.length,pK word.length,z83 word.length]) hV_hdr)
     (ket (cast (by rw[z15 word.length]) (initial word (gAnc word.length)))))
 have hRunEq:runQ (toQGateList (z16.gates [word.length]) (by rw[← z15 word.length];exact q53 word.length))
     (ket (cast (by rw[z15 word.length]) (initial word (gAnc word.length)))) =
     runQ (toQGateList ((qUBlock ubFinalVerify).gates [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]) hV_fv) ψS:=by
   have hraw:z16.gates [word.length] =
       ((qUBlock z37).gates [z85 word.length,word.length,gZ0 word.length,pW word.length,pL word.length,pK word.length,z83 word.length] ++ z23.gates [word.length]) ++
       (qUBlock ubFinalVerify).gates [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]:=by
     dsimp only[z16,qSeq,QBlock.comp,n]
     simp only[vgHdr,vgZ0,vgZ1,vgFvB,vgM,vgN,vW,vL,vK,vSm1,vS,nA,nS,nM,nK,r0]
   have hvS:QValid (z41 n) (z16.gates [word.length]):=by rw[← z15 word.length];exact q53 word.length
   dsimp only[ψS]
   rw[z67 hraw _ (hraw ▸ hvS),z17 _ _ _ _ hV_hdr hV_all hV_fv,runQ_append,runQ_append]
 rw[hRunEq]
 have ⟨hGoodS,hFailS⟩:=q74 word
 have hClFV:∀ u:Bits (z41 n),ψS u≠0->∀ q:Fin (z41 n),
     z86 n<=q.val->q.val<z86 n+ubFinalVerify.len [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]->u q=0:=
   fun u hu q h1 _=>(hGoodS u hu).2.2.2 q (by dsimp only[z86] at h1;exact h1)
 have hFV_spec:∀(u y:Bits (z41 n)),ψS u≠0 ->
     (∀ q:Fin (z41 n),q.val<z86 n\/z86 n+ubFinalVerify.len [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]<=q.val->y q=u q) ->
     HB (liftBits y) (z86 n) (ubFinalVerify.code [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]) ->
     (y ⟨z82 n,by dsimp[z82,z41,z35,fvL,pW];omega⟩=1 ->
       (N=0/\2<=M)\/(0<N/\∃ j<pS n,1<readBus u (z44 n (pS n)+j*pW n) (pW n) /\
         readBus u (z44 n (pS n)+j*pW n) (pW n)<=M/\N % readBus u (z44 n (pS n)+j*pW n) (pW n)=0)) /\
     (((N=0/\2<=M)\/(0<N/\∃ j<pS n,1<readBus u (z44 n (pS n)+j*pW n) (pW n) /\
         readBus u (z44 n (pS n)+j*pW n) (pW n)<=M/\N % readBus u (z44 n (pS n)+j*pW n) (pW n)=0)) ->
       y ⟨z82 n,by dsimp[z82,z41,z35,fvL,pW];omega⟩=1):=by
   intro u y hu hy_out hy_sat
   have hy_lt:∀ q:Fin (z41 n),q.val<z86 n->y q=u q:=fun q hq=>hy_out q (Or.inl hq)
   have hy_hdr:z28 word (q52 n) y:=
     (hGoodS u hu).1.of_agree fun q hq=>hy_lt q (by dsimp[z86];omega)
   have hsat:=ubFinalVerify_sat (b:=z86 n) (z0:=gZ0 n) (z1:=gZ1 n) (W:=pW n) (S:=pS n)
     (M:=gM n) (N:=gN n) (slots:=z86 n - (pS n+2)*pW n)
     (by rw[liftBits_lt y (by omega)];exact hy_hdr.z0)
     (by rw[liftBits_lt y (by omega)];exact hy_hdr.z1) hW2
     hy_sat.val
   have hOutE:z86 n+fvL (pW n) (pS n) - 1=z82 n:=rfl
   have hStE:z86 n - (pS n+2)*pW n=z44 n (pS n):=rfl
   have hSlotEq:∀ j<pS n,V (liftBits y) (pW n) (z44 n (pS n)+j*pW n)=readBus u (z44 n (pS n)+j*pW n) (pW n):=fun j hj=>by
     have hm:j*pW n+pW n<=pS n*pW n:=by rw[show j*pW n+pW n=(j+1)*pW n by ring];exact Nat.mul_le_mul_right _ (by omega)
     have hS2:(pS n+2)*pW n=pS n*pW n+pW n+pW n:=by ring
     have hStLe:z44 n (pS n)+(pS n+2)*pW n=z86 n:=by
       dsimp[z44,z86];omega
     exact q85 (by omega) fun q _ h2=>hy_lt q (by omega)
   have h2N:2*N<2 ^ pW n:=by
     have hNlt:N<2 ^ n:=lt_of_lt_of_le (q93 _) (Nat.pow_le_pow_right (by decide) (by simp[n]))
     have:2 ^ (n+1)<=2 ^ pW n:=Nat.pow_le_pow_right (by decide) (by dsimp[pW];omega)
     rw[pow_succ'] at this;omega
   rw[hOutE,hStE,liftBits_lt y (by dsimp[z82,z41,z35,fvL,pW];omega),
       show V (liftBits y) (pW n) (gM n)=M from hy_hdr.mB,
       show V (liftBits y) (pW n) (gN n)=N from hy_hdr.nB] at hsat
   refine⟨fun h1=>?_,fun h2=>hsat.2 h2N ?_⟩
   . rcases hsat.1 h1 with h0 | ⟨hNp,j,hj,h1',h2',h3'⟩
     . exact Or.inl h0
     . rw[hSlotEq j hj] at h1' h2' h3';exact Or.inr ⟨hNp,j,hj,h1',h2',h3'⟩
   . rcases h2 with h0 | ⟨hNp,j,hj,h1',h2',h3'⟩
     . exact Or.inl h0
     . exact Or.inr ⟨hNp,j,hj,by rw[hSlotEq j hj];exact h1',by rw[hSlotEq j hj];exact h2',by rw[hSlotEq j hj];exact h3'⟩
 have hMassS:∑ y:Bits (z41 n),Complex.normSq (ψS y)=1:=by
   dsimp only[ψS];rw[runQ_mass,runQ_mass];classical simp[ket,apply_ite Complex.normSq]
 refine⟨fun hex=>?_,fun hno=>?_⟩
 ·
   by_cases hN0:N=0
   . obtain⟨d,hd1,hdM,_⟩:=hex
     have hM2:2<=M:=by omega
     have h1:(1:ℝ)<=probEvent (fun y:Bits (z41 n)=>y ⟨z82 n,by dsimp[z82,z41,z35,fvL,pW];omega⟩=1)
         (runQ (toQGateList ((qUBlock ubFinalVerify).gates [z86 n,gZ0 n,gZ1 n,pW n,pS n,gM n,gN n,z86 n - (pS n+2)*pW n]) hV_fv) ψS):=by
       have hT:probEvent (fun _:Bits (z41 n)=>True) ψS=1:=by
         unfold probEvent;simpa only[↓reduceIte] using hMassS
       rw[← hT]
       exact q40 ubFinalVerify hfvA hFvFit hV_fv ψS (fun _=>True) _ hClFV
         fun u y hu _ hy_out hy_sat=>(hFV_spec u y hu hy_out hy_sat).2 (Or.inl ⟨hN0,hM2⟩)
     linarith
   . have hN1:1<=N:=Nat.pos_of_ne_zero hN0
     have hQG_ge:(3:ℝ) / 4<=probEvent (fun u=>z58 word (pS n) u) ψS:=by
       have hadd:=q91 (fun u=>z58 word (pS n) u) ψS
       linarith [hFailS hN1,hMassS]
     refine le_trans hQG_ge (q40 ubFinalVerify hfvA hFvFit hV_fv ψS (fun u=>z58 word (pS n) u) _ hClFV
       fun u y hu hqg hy_out hy_sat=>?_)
     exact (hFV_spec u y hu hy_out hy_sat).2 (Or.inr ⟨by omega,Phase2.queue_final_verify_complete (by omega) hqg hex⟩)
 ·
   exact q12 _ fun y hy=>by
     obtain⟨u,hu,hy_out,hy_sat⟩:=q94 ubFinalVerify hfvA hFvFit hV_fv ψS hClFV y hy
     exact fun h1=>hno (Phase2.queue_final_verify_sound ((hFV_spec u y hu hy_out hy_sat).1 h1))
theorem shor_main :
   ∀(x1:PEqualBQP.UniformLanguages.DecisionLanguage),
     (∀(x2:PEqualBQP.UniformLanguages.Word),x2 ∈ x1 ↔
       ∃(x3:ℕ),(1:ℕ)<x3 /\
         x3<=List.foldr (fun (x4:Bool) (x5:ℕ)=>(2:ℕ)*x5+bif x4 then (1:ℕ) else (0:ℕ)) (0:ℕ) (List.take (List.length x2 / (2:ℕ)) x2) /\
         x3 ∣ List.foldr (fun (x4:Bool) (x5:ℕ)=>(2:ℕ)*x5+bif x4 then (1:ℕ) else (0:ℕ)) (0:ℕ) (List.drop (List.length x2 / (2:ℕ)) x2)) ->
     ∃(x3:(x3:ℕ)->PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate x3),
       (PEqualBQP.UniformLanguages.Uniform x3 fun {_:ℕ}=>PEqualBQP.UniformLanguages.QGate.code) /\
       PEqualBQP.UniformLanguages.PolySize x3 /\
       ∃(x4:ℕ) (x5:ℕ),∀(x6:PEqualBQP.UniformLanguages.Word),
         (x6 ∈ x1->(1:ℝ)<=↑(x4*(List.length x6+(1:ℕ)) ^ x5)*PEqualBQP.UniformLanguages.acceptance x3 x6) /\
         (x6 ∉ x1->PEqualBQP.UniformLanguages.acceptance x3 x6=(0:ℝ)):=by
 intro L hL
 refine⟨z38,q48,q43,2,0,fun w=>?_⟩
 have ⟨hYes,hNo⟩:=q15 w
 have hmem:w ∈ L↔∃ d:ℕ,1<d/\d<=toNatWord (w.take (w.length / 2))/\d ∣ toNatWord (w.drop (w.length / 2)):=hL w
 refine⟨fun hw=>?_,fun hnw=>hNo (fun h=>hnw (hmem.mpr h))⟩
 have hge:=hYes (hmem.mp hw)
 simp only[pow_zero,mul_one,Nat.cast_ofNat]
 linarith
end Phase4
end PEqualBQP.Outside.L_child_91fb835c484887e87eee47b600fea4b65d016ca06498bf25263c89b33e22e480
theorem PEqualBQP.Outside.L_child_91fb835c484887e87eee47b600fea4b65d016ca06498bf25263c89b33e22e480 : ∀ (x1 : PEqualBQP.UniformLanguages.DecisionLanguage), (∀ (x2 : PEqualBQP.UniformLanguages.Word), x2 ∈ x1 ↔ ∃ (x3 : ℕ), (1 : ℕ) < x3 ∧ x3 ≤ List.foldr (fun (x4 : Bool) (x5 : ℕ) => (2 : ℕ) * x5 + bif x4 then (1 : ℕ) else (0 : ℕ)) (0 : ℕ) (List.take (List.length x2 / (2 : ℕ)) x2) ∧ x3 ∣ List.foldr (fun (x4 : Bool) (x5 : ℕ) => (2 : ℕ) * x5 + bif x4 then (1 : ℕ) else (0 : ℕ)) (0 : ℕ) (List.drop (List.length x2 / (2 : ℕ)) x2)) → ∃ (x3 : (x3 : ℕ) → PEqualBQP.UniformLanguages.Program PEqualBQP.UniformLanguages.QGate x3), (PEqualBQP.UniformLanguages.Uniform x3 fun {_ : ℕ} => PEqualBQP.UniformLanguages.QGate.code) ∧ PEqualBQP.UniformLanguages.PolySize x3 ∧ ∃ (x4 : ℕ) (x5 : ℕ), ∀ (x6 : PEqualBQP.UniformLanguages.Word), (x6 ∈ x1 → (1 : ℝ) ≤ ↑(x4 * (List.length x6 + (1 : ℕ)) ^ x5) * PEqualBQP.UniformLanguages.acceptance x3 x6) ∧ (x6 ∉ x1 → PEqualBQP.UniformLanguages.acceptance x3 x6 = (0 : ℝ)) := PEqualBQP.Outside.L_child_91fb835c484887e87eee47b600fea4b65d016ca06498bf25263c89b33e22e480.Phase4.shor_main
