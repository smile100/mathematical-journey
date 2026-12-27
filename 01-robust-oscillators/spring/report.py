from pathlib import Path
import numpy as np, pandas as pd
from weasyprint import HTML
from html import escape
root=Path.cwd()
dst=root/'out'
dst.mkdir(exist_ok=True)
(root/'tmp').mkdir(exist_ok=True)
pages=[]
teal='#04796e'; navy='#132f48';orange='#b35323';blue='#326597';lite='#dce5e7'
def tab(cols,rows,hl=[],cls=''):
 s='<table class="'+cls+'"><thead><tr>'+''.join('<th>'+x+'</th>' for x in cols.split('|'))+'</tr></thead><tbody>'
 for i,r in enumerate(rows):
  s+=('<tr class="hi">' if i in hl else '<tr>')+''.join('<td>'+str(x)+'</td>' for x in r)+'</tr>'
 return s+'</tbody></table>'
def pg(k,title,lede,body):
 i=len(pages)+1
 pages.append(f'''<section><header><span><b>SPRINGLAB</b> &nbsp; / &nbsp; 01 &nbsp; &nbsp; 应用数学实验</span><span>DRIVELAB 07 &nbsp; · &nbsp; 2026.12.27</span></header><div class="kick">{i:02d} &nbsp; / &nbsp; {k}</div><h1>{title}</h1><p class="lede">{lede}</p>{body}<footer><span>弹簧刚度二选一判别 &nbsp; · &nbsp; 数值研究 &nbsp; / &nbsp; 未做实物验证</span><b>{i:02d} &nbsp; / &nbsp; 09</b></footer></section>''')
def txt(x,y,t,fs=13,c=navy,a='start',w='normal'):
 return f'<text x="{x}" y="{y}" text-anchor="{a}" fill="{c}" font-size="{fs}" font-weight="{w}">{t}</text>'
def rect(x,y,w,h,c,r=0):return f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{c}"/>'
def line(x,y,X,Y,c=lite,w=1,ds='none'):return f'<line x1="{x}" x2="{X}" y1="{y}" y2="{Y}" stroke="{c}" stroke-width="{w}" stroke-dasharray="{ds}"/>'
def svg(h,s):return f'<svg viewBox="0 0 690 {h}" xmlns="http://www.w3.org/2000/svg">{s}</svg>'
def bars():
 s=''
 for j,(name,v,c) in enumerate([('全程恒力',1362880,'#95a8b3'),('最佳单向推力',1654736,'#7893a6'),('全程平衡反向',2735838,'#6585a0'),('五种单读数对照取优',3176242,blue),('论文方案',3220708,teal)]):
  y=16+35*j
  s+=txt(0,y+5,name,14,navy)+rect(159,y-9,413,18,'#ebeff1',3)+rect(159,y-9,v/3220708*413,18,c,3)+txt(683,y+5,f'{v:,}',15,c if j>=3 else navy,'end','bold')
 return svg(173,s)
def curve():
 c=pd.read_csv('data/rate_curve.csv');s=''
 x=lambda t:44+602*(t-.10)/.13
 y=lambda v:245-25*v
 s+=rect(x(.143908),32,x(.161118)-x(.143908),213,'#def1eb')
 for v in [0,2,4,6,8]:
  s+=line(44,y(v),648,y(v),orange if v==2 else lite,1.3,'5 3' if v==2 else 'none')+txt(31,y(v)+5,v,13,navy,'end')
 for l in [.10,.12,.14,.16,.18,.20,.22]:
  s+=txt(x(l),265,f'{l:.2f}',13,navy,'middle')
 for j,(key,t,color) in enumerate([('paper','论文方案',teal),('best','最强单读数对照',blue),('pair','恒力双读数',orange)]):
  s+=line(50+190*j,13,74+190*j,13,color,3)+txt(83+j*190,18,t,14)
  r=c.query('0.10<=L<=0.23')
  p=' '.join(f'{x(a):.2f},{y(b):.2f}' for a,b in zip(r.L,r[key+'_um']))
  s+=f'<polyline points="{p}" fill="none" stroke="{color}" stroke-width="3"/>'
  s+=f'<circle cx="{x(.15)}" cy="{y(c[key+"_um"][150])}" r="4" fill="{color}" stroke="white"/>'
 s+=txt(640,y(2)-7,'2 μm 门槛',13,orange,'end')+txt(x(.1525),53,'单次读数优势区',13,teal,'middle','bold')
 s+=txt(347,290,'增益漂移速率上限 L（每秒）',13,navy,'middle')
 return svg(295,s)
def heat():
 r=pd.read_csv('data/bench_map.csv')
 s=txt(6,17,'ρ  /  L',13)
 cc={'M':('#d4e0eb','单',navy),'B':('#91c0d5','反',navy),'T':(teal,'停','white'),'D':('#f3cead','双','#803818'),'-':('#eff1f2','×','#788994')}
 rows=[.0005,.002,.005,.008,.01,.02,.03,.05];cols=[0,.01,.04,.075,.10,.125,.15,.2,.3,.5]
 for j,k in enumerate(cols):s+=txt(96+j*62,17,f'{k:g}',13,navy,'middle')
 for i,a in enumerate(rows):
  s+=txt(54,45+27*i,f'{a*100:g}%',13,navy,'end')
  for j,k in enumerate(cols):
   v=r[(r.rho==a)&(r.rate==k)].iloc[0]['case'];c,label,co=cc[v]
   s+=rect(66+j*62,27+i*27,60,25,c,2)+txt(96+j*62,45+27*i,label,13,co,'middle')
 return svg(245,s)
def dot():
 s=txt(0,17,'控制更新率',13)+txt(170,17,'●   直接取整',13,orange)+txt(350,17,'●   周期平均',13,teal)
 for v in [0,25,50,75,100]:s+=line(103+v*5.2,26,103+v*5.2,222)+txt(103+v*5.2,244,str(v)+'%',12,navy,'middle')
 a=pd.read_csv('data/stress.csv').set_index('test')
 for j,h in enumerate([1,2,5,10,20,50]):
  y=43+33*j;s+=txt(0,y+5,f'{h} kHz',14)
  f=lambda t:a.loc[t+str(h*1000),'retain']/44466*100
  v=f('round');u=f('avg');l=103+v*5.2;r=103+u*5.2
  s+=line(l,y,r,y,'#ced9dd',3)+txt(l-10,y+5,f'{v:.1f}',13,orange,'end')+txt(r+12,y+5,f'{u:.2f}' if u<99.995 else '>99.99',13,teal)
  for xx,co in [(l,orange),(r,teal)]:s+=f'<circle cx="{xx}" cy="{y}" r="5.5" fill="{co}"/>'
 return svg(254,s)
def card(t,s):return f'<aside><b>{t}</b><p>{s}</p></aside>'
def note(s):return f'<p class="note">{s}</p>'
def h(s):return f'<h2>{s}</h2>'
def pt(s):return f'<p>{s}</p>'
css='''@page{size:A4;margin:0}*{box-sizing:border-box}body{margin:0;color:#172f44;background:white;font:15px/1.64 "Noto Sans CJK SC",sans-serif;font-variant-numeric:tabular-nums;-webkit-print-color-adjust:exact}section{position:relative;width:210mm;height:297mm;padding:13mm 15mm 15mm;break-after:page}section:last-child{break-after:auto}header,footer{display:flex;align-items:center;justify-content:space-between;color:#536979;font-size:11.5px;letter-spacing:.7px}header{border-top:4px solid #132f48;padding-top:9px}header b,footer b{color:#04796e}footer{position:absolute;left:15mm;right:15mm;bottom:9mm;border-top:1px solid #cbdadc;padding-top:8px}.kick{color:#04796e;font-weight:bold;margin-top:24px;letter-spacing:1.7px;font-size:13px}h1{font-size:29px;line-height:1.36;letter-spacing:-.4px;margin:8px 0 10px;color:#132f48}p{margin:6px 0 9px}.lede{font-size:16px;color:#425e70;line-height:1.65;margin-bottom:19px}h2{font-size:17px;line-height:1.44;margin:19px 0 9px;color:#173954}svg{display:block;width:100%;height:auto;margin:6px 0}table{border-collapse:collapse;width:100%;font-size:14px;margin:9px 0 12px;line-height:1.55}td,th{text-align:right;padding:7px 9px;border-bottom:1px solid #dce5e7}td:first-child,th:first-child{text-align:left}th{background:#eaf0f3;color:#2b495f;font-weight:600;font-size:13px}.hi{background:#e3f3ef;color:#00675d;font-weight:700}table.l td,table.l th{text-align:left;vertical-align:top}table.l td:first-child{white-space:nowrap;font-weight:600}.tight td{padding-top:5px;padding-bottom:5px}.note{font-size:12.5px;color:#556f7d;line-height:1.65}aside{background:#e7f4f0;padding:12px 16px;border-left:4px solid #04796e;margin:16px 0 12px;line-height:1.62}aside b{color:#00685d}aside p{margin:3px 0 0;font-size:14px}.kpis{display:flex;gap:10px;margin:10px 0 18px}.kpis div{background:#edf2f4;padding:14px;flex:1;color:#4b6677;font-size:13px}.kpis strong{display:block;font-size:25px;color:#132f48}a{color:#04796e;text-decoration:underline}em{color:#04796e;font-style:normal;font-weight:bold}.formula{text-align:center;background:#f0f4f6;padding:10px;font-size:17px;color:#203e58}.small{font-size:13px}.compact td{font-size:13px}'''
pg('研究结论','一次反向驱动，什么时候值得采用？','在一次短时激励后只读一个位置，精确控制反向与停止时刻能补上部分判别缺口。如果系统可以多读一次，先比较恒力加双次采样。', '''
<div class="kpis"><div><strong>158,604</strong>去重的动力学与误差组合</div><div><strong>30,371,712</strong>通过保守行程筛选的工况</div><div><strong>44,466</strong>比五种单读数对照新增通过</div></div>'''+
h('在同一套工况中，多少组能保证区分两种刚度？')+bars()+note('通过要求两模型的最坏分离距离严格大于单次误差上限的两倍。五种对照逐工况选优，详见第 2 页。统计单位是参数组合，格点密度由本研究设定。')+
h('三个影响决策的发现')+
pt('<b>允许反向很有用。</b> 与最佳单向推力相比，论文方案新增 1,565,972 组通过。在论文方案能通过的工况中，48.62% 需要超出单向推力的能力。')+
pt('<b>允许对照也反向，精确停手的额外收益变小。</b> 与五种单读数对照的最佳结果相比，新增通过只占论文通过工况的 1.38%。其中 34,052 组还留有至少 20% 的判别余量。')+
pt('<b>多读一次会改变结论。</b> 在上述 44,466 组中，恒力加两次读数也能通过 42,453 组。剩下 2,013 组没有一组同时留有 20% 余量。双读数允许增加测量，且全程恒力一般多耗指令能量。')+
card('工程建议','把“只能在终点测一次”列为首要筛选条件。普通可连续读数的弹簧台架，应把双读数阶跃列为必测对照。先验证增益漂移、阻尼与触发同步，再决定是否进入硬件开发。')+
note('研究范围为初始静止、已知质量、两种标定刚度的单自由度系统。所有通过率都属于确定性模型的网格统计，不代表现场发生率、分类准确率或产品性能承诺。'))
pg('实验设计','把论文的分离余量换成微米','假设同一滑台有两种候选刚度，初态已复零。施加相同的名义驱动，允许每种解释分别选择满足幅值与速率限制的增益。比较两组可能读数之间的最小距离。', '''
<div class="formula">m x″ + c x′ + kᵢ x = F q(t) gᵢ(t)　　|q| ≤ 1　　|gᵢ − 1| ≤ ρ　　|gᵢ′| ≤ L</div>'''+
pt('主扫描取 c = 0。以 T 为时间单位、FT²/m 为位移单位，两个无量纲频率为 T√(kᵢ/m)，漂移上限为 ℓ = LT。指令峰值由原文的 1/2 归一到 1。若每次附加位移误差属于 [−η, η]，只有 <em>Δ &gt; 2η</em> 才能保证两个读数集合不重叠。')+
h('扫描范围与筛选规则')+
tab('因素|本轮采用的离散值',[
['质量 m / kg','0.25、0.5、1、2'],['较软刚度 k₁ / N·m⁻¹','25、50、100、175、250、450、800、1,000'],['相对刚度差 δ','1%、2%、5%、10%、15%、21%、30%、50%，k₂ = (1 + δ) k₁'],['窗口 T / ms','5、10、15、20、25、30、40、50、60、70、80、100、120、160、200'],['增益半径 ρ / %','0、0.05、0.1、0.2、0.3、0.5、0.8、1、1.5、2、3、5'],['漂移上限 L / s⁻¹','0、0.002、0.005、0.01、0.02、0.04、0.05、0.075、0.1、0.125、0.15、0.2、0.3、0.5、1、2'],['指令峰值 F / N','0.1、0.25、0.5、1、2、4、6、8'],['误差上限 η / μm','0.01、0.05、0.1、0.2、0.5、1、2、3.125、5、10、20、50']],cls='l tight compact')+
pt('只保留 T√(k₂/m) ≤ 0.8，得到 361,344 组物理参数。利用线性缩放展开 8 档力、12 档误差，共 34,689,024 组。以 (1 + ρ)FT²/(2m) ≤ 5 mm 筛选，余 30,371,712 组。该上界只管观察窗内行程，超限组未判失败。')+
h('同峰值、同窗口、同一次读数的五种对照')+
tab('对照|允许做什么',[
['① 全程恒力','从起点到终点始终向一个方向施加峰值力。'],['② 最佳单向推力','可任意调制同向推力。最优解为在有效区间满幅推动并提前停。'],['③ 全程平衡反向','调整一次反向时刻，使高频模型的标称终端响应为零。'],['④ 忽略漂移的设计','按 L = 0 求最优输入，评价时恢复真实的 L。'],['⑤ 全程反向调优','始终满幅，数值搜索反向时刻，允许反向阶段退化，不能提前停。']],cls='l tight compact')+
note('对照包含自建强基线，均按本研究的目标调参。五者逐组取最大值，避免只同未调优的恒力比较。没有对工业界所有传统辨识算法做排名。'))
pg('台架算例','70 毫秒内，何时必须提前停？','质量 1 kg，刚度 100 或 121 N/m，峰值 2 N，增益误差 ±2%，位移误差上限 1 μm。下图只改变增益漂移速率。纵轴为最坏分离距离，单位 μm。',curve()+
note('阴影区为论文通过而最强单读数对照未通过的区间，圆点表示 L = 0.15 s⁻¹。双读数按第 5 页五个时刻择优。对照与论文均已按每个漂移上限重新计算。')+
tab('L / s⁻¹|最强单读数对照|论文方案|恒力双读数|单读数决策',[
['0.050','14.066','14.066','5.804','普通反向足够'],['0.125','4.429','4.855','4.027','两者均可用'],['0.150','1.217','2.720','3.449','精确停手有效'],['0.200','0','0.465','2.326','单读数不够'],['0.300','0','0','0.248','均未达到门槛']],hl=[2],cls='tight')+
h('把 L = 0.15 s⁻¹ 变成一条可测试的指令')+
pt('在 70 ms 内，增益最大变化量为 0.0105，即 1.05 个百分点。先施加 +2 N，到 <b>16.334 ms</b> 切为 −2 N，到 <b>39.323 ms</b> 停止，在 <b>70 ms</b> 读取位置。这个指令的平方积分为全程峰值的 56.18%。')+
pt('加入 ±1 μm 误差后，软弹簧的读数区间为 [7.034, 20.247] μm，硬弹簧为 [−6.314, 6.314] μm。判别阈值可取 <em>6.674 μm</em>。超出两段预测区间的读数应触发模型复核。')+
card('本算例的有效窗口','单读数优势约在 L = 0.1439 至 0.1611 s⁻¹。要求 Δ ≥ 2.4 μm 时，上端缩至约 0.1547 s⁻¹。固定 L = 0.15 时，两者的 η 上限约为 0.609 和 1.360 μm，等于上限时不通过。'))
pg('适用边界','漂移过慢或过快，都可能用不上精确停手','下图沿用第 3 页台架，按最简单的可用手段分别标记。纵向为增益误差半径，横向为漂移速率上限（s⁻¹）。双读数增加了一个观测时刻。',heat()+
pt('<b>单</b>　单向已足够　　<b>反</b>　普通反向可用　　<em>停</em>　单读数中仅论文通过，双读数也可用<br><b>双</b>　只有双读数通过　　<b>×</b>　所列方法均不能保证通过')+
h('从具体台架推广到其他质量和刚度')+
pt('用 d = (X − Y)/(X + Y) 衡量两种响应的相对差异，r 为剩余时间占比。令 R 为 d(r) ≤ ρ 的最右点，ℓᴿ = (1 − ρ) d′(R)/(1 − d(R))。下列比值由每组参数自己确定。')+
tab('条件|全网格中观察到的含义',[
['ρ = 0','单向恒力已经最优。标定足够好时，应先看简单方案能否过线。'],
['ρ ≥ d(1)','任何单向输入的最坏分离都为零。44,466 组新增通过中，93.79% 在此区间。'],
['0.55 &lt; LT/ℓᴿ ≤ 0.80','覆盖 39,188 组新增通过，占 88.13%。这是筛选线索，不是普适最优区间。'],
['LT ≥ ℓᴿ','若 ρ ≥ d(1)，单终点完全不可分。若 ρ &lt; d(1)，最优单向推力已足够达到全局最优。']],cls='l tight compact')+
h('读数误差增大后，新增机会快速减少')+
tab('η / μm|论文通过|超出最佳单向|超出五种对照|其中留余 20%',[
['0.01','881,471','483,199','23,519','20,061'],['0.1','543,576','268,856','6,186','4,141'],['0.5','285,875','125,075','1,041','446'],['1','189,853','76,397','320','105'],['2','110,077','38,861','84','12'],['5','39,721','9,961','9','0']],hl=[3],cls='tight')+
note('各行分母均为 2,530,976 组。留余 20% 要求对照未过线且论文 Δ ≥ 1.2 × 2η。该筛选线由本研究设定。'))
pg('改变观测条件','多读一个位置，能替代一次精确反向吗？','保持力上限和截止时间不变，改用全程恒力。在中途 hT 和终点 T 各读一次。两次测量共享同一条增益轨迹，每个读数均允许有 ±η 的独立有界误差。',
pt('取分数 S = (1 − λ)x(T) − λx(hT)，0 ≤ λ ≤ 1。权重绝对值之和等于 1，因此分数的误差仍不超过 η。针对每组环境选择最有利的 λ，并在 h = 0.50、0.60、0.65、0.70、0.75 中选一个时刻。实际只用两次读数。')+
h('三组对照，最坏分离距离均以 μm 计')+
tab('工况|最强单读数对照|论文方案|双读数择优|32 次等间隔读数',[
['A　原文算例','0','0.259','1.097','1.096'],['B　单读数优势','1.217','2.720','3.449','3.458'],['C　两次也未通过','1.846','2.126','1.906','1.909']],hl=[1])+
note('32 次列由独立网格线性规划估计，等间隔时刻不一定包含最佳双读数时刻，故结果可略低。双次及多次均施加全程恒力。')+
pt('<b>A</b>　1 kg，50 / 60.5 N/m，80 ms，1 N，ρ = 2%，L ≈ 0.108629 s⁻¹。把读数从终点一次改为 56、80 ms 两次，η 的允许上限从约 0.130 μm 提高到 0.549 μm。')+
pt('<b>B</b>　第 3 页台架，L = 0.15 s⁻¹。取 49 和 70 ms 两次，λ ≈ 0.6655。若要求相同指令平方积分，把全程恒力降到约 1.499 N，双读数距离降为 2.585 μm，低于论文的 2.720 μm。')+
pt('<b>C</b>　2 kg，250 / 325 N/m，60 ms，2 N，ρ = 1.5%，L = 0.20 s⁻¹。η = 1 μm 时，只有论文方案过线，但超出 2 μm 门槛仅 0.126 μm，实际复现较难。')+
h('对全部 44,466 组新增通过，再增加恒力双读数对照')+
tab('双读数条件|论文仍独自过线|其中留余 20%',[
['中途时刻固定为一半','3,689','10'],['五个候选时刻择优','2,013','0'],['五个时刻择优，恒力缩至等指令平方积分','4,039','15']],hl=[1])+
card('如何读这个反例','五个单读数对照加上双读数后，在 84,707 个论文归一化距离大于 10⁻¹⁰ 的去重组合中，论文相对这组对照的最大观察增幅为 16.34%。它没有推翻单终点最优性。额外读数改变了可用信息。')+
note('在全部保留工况中，论文通过而恒力双读数不通过的有 574,872 组，反向情形有 119,297 组。两种方案各有适用场景。'))
pg('控制器实现','控制周期怎么处理，比单纯提频更重要','只复测相对五种单读数对照新增通过的 44,466 组。保留率表示这些工况换成实际保持指令后，仍超过原门槛的比例。没有重新挑选工况，也没有把它当作新环境下的胜率。',dot()+
h('两种执行方式的差别')+
pt('<b>直接取整</b>　将反向和停止时刻各自移到最近的控制时钟边沿。1 kHz 下仅 7,153 组仍通过，32,487 组的最坏距离直接降至零。')+
pt('<b>周期平均</b>　每个时钟周期输出理想指令在该周期的平均值。跨越切换点时允许中间幅度，其他周期不变。1 kHz 下 39,820 组通过，5 kHz 下 44,305 组通过。')+
card('在工况 B 上如何实施','1 ms 周期下，16 到 17 ms 的平均力约为 −0.666 N，39 到 40 ms 为 −0.645 N。直接取整只剩 1.069 μm，周期平均仍有 2.716 μm。后者过线，但要求执行器能准确跟踪中间幅度。')+
h('加入已知阻尼后的保留率')+
tab('软弹簧阻尼比|原脉冲|修正反向时刻|工况 B 原脉冲距离',[
['1%','94.10%','98.90%','2.671 μm'],['5%','59.47%','95.93%','2.345 μm'],['10%','31.59%','93.03%','1.556 μm'],['20%','10.27%','87.94%','0.120 μm']],cls='tight')+
note('两种模型共享相同物理阻尼系数 c，软侧阻尼比 ζ = c/(2√(mk₁))。修正保留停手时刻，按阻尼核匹配原高频响应的正负权重比例。这是探索性改法，没有阻尼下的全局最优性证明。'))
pg('不确定性压力测试','已知延迟和未知延迟，结论差别很大','激励整体延后，但观测时刻固定。已知延迟时允许重算判别区间。延迟未知时，同一读数可能由不同模型、不同延迟共同解释。后一种情况更接近未同步的台架。',
h('仍可能过线的组数与案例 B 的分离距离')+
tab('延迟上限|已知固定延迟|延迟未知，至多|B 已知 / μm|B 未知上界 / μm',[
['0 μs','44,466','44,466','2.720','2.720'],['5 μs','43,092','27,918','2.716','2.641'],['10 μs','42,098','21,190','2.713','2.561'],['20 μs','40,514','13,936','2.705','2.403'],['50 μs','36,939','5,888','2.684','1.929'],['100 μs','32,799','2,135','2.648','1.138'],['500 μs','17,617','11','2.363','0']],hl=[4],cls='tight')+
note('未知延迟取连续区间 [0, 上限]。只用两个端点生成的输出区间凸包做必要条件。真实可达集合因连续性包含该凸包，故“至多”有方向性，不能把通过端点检查写成全区间通过。')+
card('工况 B 的优先排查项','若 0 至 50 μs 的延迟无法标定，端点已把可保证距离压至最多 1.929 μm，低于 2 μm 门槛。计算交点约 45.5 μs，仅为必要筛选值。优先测量力建立时刻与实际采样时刻的相对偏差。')+
h('阻尼估计同样会改变判别阈值')+
pt('工况 B 的软侧阻尼比若准确已知为 5%，直接使用原脉冲仍有 2.345 μm。若只知道在 4.5% 至 5% 之间，用区间两端计算的距离上界已降到 0.703 μm。即使每个固定模型都容易分开，也可能找不到适用于全部模型的阈值。')+
h('误差叠加时，不宜单独修正一个因素')+
pt('5 kHz 周期平均、1% 已知阻尼和 100 μs 已知延迟同时存在时，原指令仍有 36,222 组达到门槛。只按阻尼修正反向时刻后降至 32,702 组。建议把控制器、延迟与阻尼放在同一个响应模型中重新设计。')+
note('本页属于固定输入的迁移压力测试。未对不确定延迟重新优化所有驱动，也没有证明重新设计之后仍不可行。'))
pg('从数值到台架','把误差预算与硬件规格逐项对齐','网格中的质量、力和刚度参考公开台架量级。增益半径、增益漂移、阻尼与时钟误差均是敏感性假设，尚未对任何一台设备实测。不同设备只分别用于核对量级。',
h('三个值得提前排除的误判')+
pt('<b>弹簧标签不能代替标定。</b> PASCO ME-8970 的 25 至 50 N/m 弹簧标示公差 ±5% [1]。若两类独立取此公差，则相对差 δ ≤ 1.05/0.95 − 1 ≈ 10.53% 时区间重叠。仅凭实际刚度无法保证区分两个标签。需要测定两支样件或改为检测同一试件的变化。')+
pt('<b>重复性不能直接当成 η。</b> KEYENCE LK-H020 的测量范围为 ±3 mm，标称线性度 ±0.02% 满量程，折合 ±1.2 μm。0.02 μm 重复性对应 16,384 次平均 [2]。应实测单次动态读数误差、温漂与时延。工况 B 的全程行程保守界为 4.998 mm，不能据此确认该传感器能覆盖。')+
pt('<b>推力够大时仍可能读不清。</b> ECP 210 的标示输出为 8 N，编码器为 160 计数/mm [3]，每计数 6.25 μm。若按半格量化误差作最坏界，仅量化就需要 Δ &gt; 6.25 μm。工况 B 低于门槛。该台手册列出的 175、450、800 N/m 弹簧用于选择扫描量级 [4]。')+
h('优先做的三项台架试验')+
tab('阶段|动作及停止条件',[
['01　标定','测等效质量、预载后刚度及阻尼。用带时间戳的力与位移数据标定 ρ、L、延迟、初态残差和 η。过零附近单独核验摩擦和加性力误差。'],
['02　对照','首选 B，复测低漂移 0.05、中漂移 0.15、高漂移 0.20 s⁻¹ 三档。交错运行最佳单向、全程反向、论文脉冲、双读数恒力。盲化弹簧标签并留出独立校验批次。'],
['03　决策','只有在实测误差预算下仍能跨过 2η、留余充分且中途读数确实受限时，才推进精确停手。若可增加读数，先复核双读数与等指令能量对照。']],cls='l compact')+
card('建议先做一次可证伪的演示','工况 B 预期全程反向不通过、论文与双读数通过。若独立重复中有读数落在事前计算的区间外，先否定当前误差模型。有限次试验没有出现失败，不能代替最坏情况证明。')+
note('开始实物实验前需另核对执行器带宽、峰值持续时间、水平或重力补偿工况、预载线性区、观察后余振与限位。未仿真库仑摩擦、间隙、温漂、多模态、力饱和与有限压摆率。'))
pg('方法、核验与出处','结果如何复核','原始依据为用户提供的 DriveLab-07 正文第 2 至 8 节。本次重新实现接触构造与最坏增益求解，新增物理扫描、双读数对照和硬件敏感性分析。',h('计算方法')+
pt('取 r = 剩余时间/T，pᵢ = T√(kᵢ/m)，Kᵢ = sin(pᵢr)/pᵢ。按论文两条加权平衡式与上下接触条件二分求 s、b。实际反向和停止时刻为 T(1−b)、T(1−s)。退化为单向时 s=b，完全抵消时 s=b=1。')+
pt('固定输入令 Wᵢ = Kᵢq，Aᵢ = ∫Wᵢ，Nᵢ 为 ∫Wᵢφ 在 |φ| ≤ ρ、变化速率 ≤ LT 下的最大值。归一化分离距离为 max(0, |A₁−A₂|−N₁−N₂)。若 W 从负转正，固定变号点的 φ 值后，最不利偏差为以速率 LT 上升且截在 ±ρ 的直线。沿截距求凹函数最大值，对每段解析积分。')+
pt('最佳单向距离是 ∫[(1−ρ)K₁−(1+ρ)K₂]₊。全程反向对照先扫描 33 个时刻与平衡、静态候选，再局部细化。双读数的有效核为 (1−λ)Kᵢ(r)−λKᵢ([r−1+h]₊)，符号至多变化一次，反向后同法求支持值。')+
h('独立数值核验')+
tab('项目|核验结果',[
['原文算例','复现反向 11.77154 ms、停止 25.76912 ms。物理距离 0.259154 μm，对应原文 1.29577 × 10⁻⁵。'],
['无切换次数限制的 LP','60 组，256 与 1,024 格。细网格 47 个正值案例最大相对偏差 0.00754% 以内，全部最大归一化绝对偏差 2.82 × 10⁻⁹。'],
['恒力轨迹 LP','60 组 × 2 套网格 × 4 种采样次数。半程双读数在 512 格的最大归一化绝对偏差 3.27 × 10⁻⁹ 以内。另核验 B、C 的 5 种双读数时刻及 8、32 次读数。'],
['全程反向对照','240 组，每组额外遍历 1,001 个时刻，未发现优于原数值搜索的结果。此项不构成全局最优证明。']],cls='l compact')+
note('模型计算采用双精度，判别阈值另加 10⁻⁹ μm 数值容差。未重新审计原文 Lean 脚本，也没有对本次新增数值结果进行形式化验证。复现包内有全部参数、结果及独立核验脚本。')+
h('公开规格索引　·　点击查阅')+
'''<p class="small">[1] <a href="https://www.pasco.com/products/lab-apparatus/mechanics/springs-and-oscillations/me-8970">PASCO　ME-8970 弹簧规格</a>　　[2] <a href="https://www.keyence.com/products/measure/laser-1d/lk-g5000/models/lk-h020/">KEYENCE　LK-H020 规格及脚注</a><br>[3] <a href="https://www.ecpsystems.com/docs/ECP_Rectilinear_Model_210.pdf">ECP　Model 210 产品页</a>　　　　 [4] <a href="https://www.cpdee.ufmg.br/~palhares/Manual_210.pdf">ECP　Model 210 手册 §2.2.2</a></p>''')
css+='''section:nth-child(2),section:nth-child(3),section:nth-child(4),section:nth-child(5),section:nth-child(6){font-size:14.3px;line-height:1.57}section:nth-child(2) td,section:nth-child(4) td{padding:4px 7px;font-size:13px}section:nth-child(2) h2,section:nth-child(4) h2,section:nth-child(5) h2{margin-top:13px}section:nth-child(3) svg,section:nth-child(4) svg{width:94%;margin-left:3%}section:nth-child(5) td{padding:6px 8px}section:nth-child(4) .lede,section:nth-child(2) .lede{margin-bottom:12px}'''
css+='''section:nth-child(4) svg{width:89%;margin-left:5.5%}section:nth-child(4) td{padding:3.5px 7px}section:nth-child(4) .note{font-size:12px}'''
def build():
 file=root/'tmp'/'report.html'
 file.write_text('<!doctype html><html lang="zh"><meta charset="utf-8"><title>SpringLab 01 · 弹簧质量系统工程可行性研究</title><style>'+css+'</style><body>'+' '.join(pages)+'</body></html>')
 doc=HTML(filename=str(file)).render()
 print('count',len(doc.pages))
 for i,pg in enumerate(doc.pages):
  sect=pg._page_box.children[0].children[0].children[0]
  print('page',i+1,[(x.element_tag,round(x.position_y+x.height)) for x in sect.children[-3:]])
 doc.write_pdf(str(dst/'SpringLab-01.pdf'))
if __name__=='__main__':build()
