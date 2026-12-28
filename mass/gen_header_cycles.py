"""Run beside gen_wave_cases.py and MarkerBand.lean. Lean verifies every certificate."""
from pathlib import Path
p=Path(__file__).with_name('gen_wave_cases.py')
s=p.read_text().replace('ChainBand','MarkerBand').replace('Path(__file__)','p').replace('import WaveCycle','import WaveCycle\nimport MarkerBand').replace('namespace WaveReturn','open WaveReturn\nnamespace CountLift.Header.Cert').replace('end WaveReturn','end CountLift.Header.Cert')
s=s.replace('b∈tips','b∈MarkerBand.band').replace('simp only [tips,','simp only [MarkerBand.band,').replace('rcases tip with rfl|rfl','rcases tip with '+'|'.join(['rfl']*16)).replace('in [6,14]','in range(16)')
exec(s)
